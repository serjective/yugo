#include "../lean/library.h"
#include "../portable/library.h"
#include "program.h"
#include "yugo/json.h"
#include "yugo/sha256.h"
#include <algorithm>
#include <span>
#include <sstream>

namespace yugo::proof::exec {
namespace {
class Emitter {
  public:
    Emitter(const Program& p, const ProofExportOptions& o, ProofExportReport& r)
        : p_(p), options_(o), report_(r), lean_(o.backend == Backend::Lean) {}
    void run() {
        for (const auto& component : p_.components) {
            Sha256 hash;
            for (auto member : component) {
                const auto& f = p_.functions[member.value];
                hash.update(f.identity);
                interface_functions_.emplace(f.interface_name, member);
                if (component.size() > 1) {
                    hash.update("\n");
                }
            }
            module_names_.push_back("YugoF" + hex_digest(hash.finish()).substr(0, 24));
        }
        const auto& library =
            lean_ ? lean::library_files() : portable::library_files(options_.backend);
        for (const auto& file : library) {
            if (lean_ || file.path == "YugoExecScript.sml" || file.path == "YugoExecMono.sml" ||
                file.path == "YugoExecLibScript.sml" || file.path == "YugoExecTactics.sml") {
                add(std::string(file.path), std::string(file.content));
            }
        }
        std::string types = header("YugoTypes", {"YugoExec"});
        for (uint32_t i = 1; i < p_.types.size(); ++i) {
            types += declaration(TypeId{i});
        }
        add(file("YugoTypes"), types + footer());
        for (const auto& component : p_.components) {
            const auto& first = p_.functions[component.front().value];
            if (component.size() > 1 ||
                std::find(first.dependencies.begin(), first.dependencies.end(),
                          component.front()) != first.dependencies.end()) {
                recursive_component(component);
            } else {
                function(first);
            }
        }
        std::vector<std::string> roots;
        for (auto id : p_.roots) {
            const auto name = module(p_.functions.at(id.value));
            if (std::find(roots.begin(), roots.end(), name) == roots.end()) {
                roots.push_back(name);
            }
        }
        std::string exports = header("YugoExport", roots);
        if (!lean_) {
            // HOL theory imports do not re-export their ML bindings. Give authors
            // a single readable import for the public rules of the whole closure.
            for (const auto& symbol : report_.symbols) {
                const auto f_id = interface_functions_.at(symbol.interface_name);
                const auto& f = p_.functions[f_id.value];
                std::vector<std::string> names{
                    f.interface_name + "_def", f.interface_name + "_valid_def",
                    f.interface_name + "_runs_def", f.interface_name + "_runs_eq"};
                for (auto b : f.loops) {
                    names.push_back(loop_name(f, b) + "_def");
                    names.push_back(loop_name(f, b) + "_eq");
                }
                for (const auto& name : names) {
                    exports += "val " + name + " = save_thm (\"" + name + "\", " + module(f) +
                               "Theory." + name + ");\n";
                    if (exports.size() > options_.bytes) {
                        throw Failure({}, "proof interface byte budget exhausted", "E0900");
                    }
                }
            }
        }
        add(file("YugoExport"), exports + footer());
    }

  private:
    const Program& p_;
    const ProofExportOptions& options_;
    ProofExportReport& report_;
    bool lean_;
    size_t bytes_ = 0;
    mutable size_t print_work_ = 0;
    std::vector<std::string> module_names_;
    std::map<std::string, cfg::FunctionId> interface_functions_;
    std::map<std::string, std::string> recursive_calls_;
    bool recursive_equations_ = false;
    unsigned temporary_ = 0;
    std::string fresh() {
        return "v" + std::to_string(++temporary_);
    }
    std::string flag(bool b) const {
        return b ? (lean_ ? "true" : "T") : (lean_ ? "false" : "F");
    }
    std::string module(const Function& f) const {
        return module_names_.at(f.component);
    }
    std::string file(const std::string& module) const {
        return module + (lean_ ? ".lean" : "Script.sml");
    }
    void add(std::string path, std::string text) {
        if (text.size() > options_.bytes - std::min(bytes_, options_.bytes)) {
            throw Failure({}, "proof export byte budget exhausted", "E0900");
        }
        bytes_ += text.size();
        report_.artifacts.push_back({std::move(path), std::move(text)});
    }
    std::string header(const std::string& name,
                       const std::vector<std::string>& dependencies) const {
        std::string out = lean_ ? "-- Generated executable semantics; translator is trusted.\n"
                                : "(* Generated executable semantics; translator is trusted. *)\n";
        if (lean_) {
            for (const auto& d : dependencies) {
                out += "import " + d + "\n";
            }
            return out + "set_option autoImplicit false\nset_option linter.unusedVariables "
                         "false\nset_option linter.defProp false\n"
                         "set_option linter.unusedSimpArgs false\n"
                         "set_option maxRecDepth 8192\n\n";
        }

        out += "open HolKernel Parse boolLib bossLib;\nopen arithmeticTheory listTheory "
               "integerTheory wordsTheory integer_wordTheory;\n";
        if (name.starts_with("YugoF")) {
            out += "open YugoExecTheory YugoExecMono;\n";
        }
        for (const auto& d : dependencies) {
            out += "open " + d + "Theory;\n";
        }
        return out + "val _ = new_theory \"" + name + "\";\n\n";
    }
    std::string footer() const {
        return lean_ ? "" : "val _ = export_theory();\n";
    }
    std::string monotonicity(const Function& f) const {
        const auto eval = f.name + "_eval", state = f.name + "_state";
        std::string out;
        if (lean_) {
            out = "theorem " + eval + "_approx (n m : Nat) (h : n ≤ m) (s : " + state +
                  ") :\n"
                  "    YugoExec.Approx (" +
                  eval + " n s) (" + eval +
                  " m s) := by\n"
                  "  induction n generalizing m s with\n"
                  "  | zero => exact Or.inl rfl\n"
                  "  | succ n ih =>\n"
                  "    cases m with\n"
                  "    | zero => omega\n"
                  "    | succ m =>\n"
                  "      have hnm : n ≤ m := Nat.le_of_succ_le_succ h\n"
                  "      cases s <;> simp only [" +
                  eval + "_succ, " + eval + "_step" +
                  "]\n"
                  "      all_goals\n"
                  "        repeat' first\n"
                  "          | yugo_exec_refl\n"
                  "          | yugo_exec_apply " +
                  eval + " using ih; exact hnm\n";
            for (auto d : f.dependencies) {
                out += "          | yugo_exec_apply " + p_.functions[d.value].name + " using " +
                       p_.functions[d.value].name + "_approx; exact hnm\n";
            }
            out += "          | yugo_exec_apply YugoExec.bind using YugoExec.approx_bind\n         "
                   " | (intro x)\n          | (split)\n\n";
        } else {
            out = "val " + eval + "_approx = store_thm (\"" + eval +
                  "_approx\",\n"
                  "    ``!(n:num) m s. n <= m ==> ygx_approx (" +
                  eval + " n s) (" + eval +
                  " m s)``,\n"
                  "    Induct_on `n` >- simp [" +
                  eval +
                  "_def, ygx_approx_def] >>\n"
                  "    Cases_on `m` >- simp [] >>\n"
                  "    PURE_REWRITE_TAC [arithmeticTheory.LESS_EQ_MONO] >> rpt strip_tac >>\n"
                  "    Cases_on `s` >> PURE_REWRITE_TAC [" +
                  eval +
                  "_def] >>\n"
                  "    YugoExecMono.tac [";
            for (size_t i = 0; i < f.dependencies.size(); ++i) {
                out += (i ? ", " : "") + p_.functions[f.dependencies[i].value].name + "_approx";
            }
            out += "]);\n\n";
        }
        return out + function_approximation(f);
    }
    std::string function_approximation(const Function& f) const {
        const auto eval = f.name + "_eval";
        std::string out, params, args;
        for (auto input : f.inputs) {
            auto name = local(input);
            params += " (" + name + (lean_ ? " : " : ":") + type(parameter_type(f, input)) + ")";
            args += " " + name;
        }
        if (lean_) {
            out += "theorem " + f.name + "_approx (n m : Nat) (h : n ≤ m)" + params +
                   " :\n"
                   "    YugoExec.Approx (" +
                   f.name + " n" + args + ") (" + f.name + " m" + args +
                   ") :=\n"
                   "  " +
                   eval + "_approx n m h _\n\n";
            out += "theorem " + f.name + "_monotone" + params + " : YugoExec.Monotone (fun n => " +
                   f.name + " n" + args +
                   ") :=\n"
                   "  YugoExec.monotone_of_approx (fun n m h => " +
                   f.name + "_approx n m h" + args + ")\n\n";
        } else {
            out += "val " + f.name + "_approx = store_thm (\"" + f.name +
                   "_approx\",\n"
                   "    ``!(n:num) m" +
                   params + ". n <= m ==> ygx_approx (" + f.name + " n" + args + ") (" + f.name +
                   " m" + args +
                   ")``,\n"
                   "    simp [" +
                   f.name + "_def, " + eval + "_approx]);\n\n";
            out += "val " + f.name + "_monotone = store_thm (\"" + f.name +
                   "_monotone\",\n"
                   "    ``" +
                   (params.empty() ? "" : "!" + params + ". ") + "ygx_monotone (\\n. " + f.name +
                   " n" + args +
                   ")``,\n"
                   "    rpt gen_tac >> match_mp_tac ygx_monotone_of_approx >> simp [" +
                   f.name + "_approx]);\n\n";
        }
        return out;
    }
    std::string app(std::string f, const std::vector<std::string>& args) const {
        size_t size = f.size() + 2;
        for (const auto& a : args) {
            if (a.size() > options_.bytes || size > options_.bytes - a.size()) {
                throw Failure({}, "proof expression byte budget exhausted", "E0900");
            }
            size += a.size() + 3;
        }
        print_work_ += size;
        if (print_work_ > options_.bytes * 8) {
            throw Failure({}, "proof printer work budget exhausted", "E0900");
        }
        f.reserve(size);
        for (const auto& a : args) {
            f += " (" + a + ")";
        }
        return "(" + f + ")";
    }
    std::string lambda(const std::string& name, const std::string& body) const {
        return lean_ ? "(fun " + name + " => " + body + ")" : "(\\" + name + ". " + body + ")";
    }
    std::string bind(const std::string& value, const std::string& name,
                     const std::string& body) const {
        // Pure instructions need no result match. Keeping them as lets avoids
        // exponential kernel reduction of nested bind/ok terms in downstream proofs.
        constexpr std::string_view pure_prefix = "(YugoExec.Result.ok ";
        if (lean_ && value.starts_with(pure_prefix) && value.ends_with(')')) {
            return let(name,
                       value.substr(pure_prefix.size(), value.size() - pure_prefix.size() - 1),
                       body);
        }
        return app(lean_ ? "YugoExec.bind" : "ygx_bind", {value, lambda(name, body)});
    }
    std::string let(const std::string& name, const std::string& value,
                    const std::string& body) const {
        return "(let " + name + (lean_ ? " := " : " = ") + value + (lean_ ? ";\n" : " in\n") +
               body + ")";
    }
    std::string ok(const std::string& value) const {
        return app(lean_ ? "YugoExec.Result.ok" : "YgxOk", {value});
    }
    std::string trap(unsigned n) const {
        return app(lean_ ? "YugoExec.Result.trap" : "YgxTrap", {std::to_string(n)});
    }
    std::string exhausted() const {
        return lean_ ? "YugoExec.Result.exhausted" : "YgxExhausted";
    }
    std::string result(const std::string& t) const {
        return lean_ ? "YugoExec.Result " + t : "(" + t + ") ygx_result";
    }
    std::string local(uint32_t i) const {
        return "l" + std::to_string(i);
    }
    std::string type(TypeId id) const {
        const auto& t = p_.type(id);
        switch (t.kind) {
        case TypeKind::Void:
            return lean_ ? "Unit" : "unit";
        case TypeKind::Bool:
            return lean_ ? "Bool" : "bool";
        case TypeKind::Integer:
            return lean_ ? "(BitVec " + std::to_string(t.bits) + ")"
                         : "(" + std::to_string(t.bits) + " word)";
        case TypeKind::Array:
        case TypeKind::ReadSpan:
        case TypeKind::Bytes:
            return lean_ ? "(List " + type(t.element) + ")" : "(" + type(t.element) + " list)";
        case TypeKind::WriteSpan:
            return lean_ ? "YugoExec.SpanRange" : "(num # num)";
        case TypeKind::SpanPair: {
            const auto element = type(t.fields.front().type);
            return pair({element, element}, true);
        }
        case TypeKind::FixedRegion:
            return lean_ ? "YugoExec.FixedRegion" : "(num # num # num)";
        case TypeKind::GrowableRegion:
            return lean_ ? "YugoExec.GrowableRegion" : "((num # num # num) # num)";
        case TypeKind::SubRegion:
            return lean_ ? "YugoExec.SubRegion"
                         : "(((num # num # num) # (num # num # num)) option)";
        case TypeKind::RegionLocal:
            return type(t.element);
        case TypeKind::Allocator:
            return lean_ ? "(List Bool)" : "(bool list)";
        case TypeKind::Option:
            return lean_ ? "(Option " + type(t.element) + ")" : "(" + type(t.element) + " option)";
        case TypeKind::Reference:
            throw Failure({}, "reference escaped executable place lowering");
        default:
            return t.name;
        }
    }
    std::string unit() const {
        return "()";
    }
    std::string ctor(const Type& t, size_t variant = 0) const {
        auto name = t.kind == TypeKind::Record ? "mk" : "c" + std::to_string(variant);
        return t.name + (lean_ ? "." : "_") + name;
    }
    std::string match(const std::string& subject,
                      const std::vector<std::pair<std::string, std::string>>& cases) const {
        std::string out =
            "(" + std::string(lean_ ? "match " : "case ") + subject + (lean_ ? " with\n" : " of\n");
        for (size_t i = 0; i < cases.size(); ++i) {
            out += (i || lean_ ? "| " : "") + cases[i].first + " => " + cases[i].second + "\n";
        }
        return out + ")";
    }
    std::string def(const std::string& name,
                    const std::vector<std::pair<std::string, std::string>>& params,
                    const std::string& t, const std::string& value, bool equation = false) const {
        std::string out;
        if (lean_) {
            out = std::string(lean_ ? "def " : "Definition ") + name;
            for (const auto& [p, ty] : params) {
                out += " (" + p + " : " + ty + ")";
            }
            out += " : " + t + " :=\n  " + value + "\n\n";
            if (equation) {
                out += "theorem " + name + "_def";
                std::string args;
                for (const auto& [p, ty] : params) {
                    out += " (" + p + " : " + ty + ")";
                    args += " " + p;
                }
                out += " : " + name + args + " = " + value + " := rfl\n\n";
            }
            return out;
        }
        out = "val " + name + "_def = Define `" + name;
        for (const auto& [p, ty] : params) {
            out += " (" + p + ":" + ty + ")";
        }
        return out + " : " + t + " =\n  " + value + "`;\n\n";
    }
    std::string accessor(const Type& t, size_t i, const std::string& value) const {
        if (t.kind == TypeKind::SpanPair) {
            return component(value, i, t.fields.size());
        }
        return app(t.name + "_f" + std::to_string(i), {value});
    }
    std::string conjunction(const std::vector<std::string>& predicates) const {
        if (predicates.empty()) {
            return lean_ ? "True" : "T";
        }
        std::string s;
        for (const auto& x : predicates) {
            s += (s.empty() ? "" : lean_ ? " ∧ " : " /\\ ") + x;
        }
        return "(" + s + ")";
    }
    std::string valid(TypeId t, const std::string& value) const {
        auto k = p_.type(t).kind;
        if (k == TypeKind::RegionLocal) {
            return valid(p_.type(t).element, value);
        }
        if (k == TypeKind::Void || k == TypeKind::Bool || k == TypeKind::Integer ||
            k == TypeKind::FixedRegion || k == TypeKind::SubRegion ||
            k == TypeKind::GrowableRegion || k == TypeKind::Allocator) {
            return lean_ ? "True" : "T";
        }
        return app(p_.type(t).name + "_valid", {value});
    }
    std::string declaration(TypeId id) const {
        const auto& t = p_.type(id);
        const bool list =
            t.kind == TypeKind::Array || t.kind == TypeKind::ReadSpan || t.kind == TypeKind::Bytes;
        if (t.kind != TypeKind::Record && t.kind != TypeKind::Enum && !list) {
            return {};
        }
        std::string out;
        if (!list) {
            out =
                lean_ ? "inductive " + t.name + " where\n" : "val _ = Datatype `" + t.name + " =\n";
            const auto count = t.kind == TypeKind::Record ? 1 : t.variants.size();
            for (size_t v = 0; v < count; ++v) {
                const auto& fields =
                    t.kind == TypeKind::Record ? t.fields : p_.type(t.variants[v].payload).fields;
                auto constructor =
                    lean_ ? (t.kind == TypeKind::Record ? "mk" : "c" + std::to_string(v))
                          : ctor(t, v);
                out += (v || lean_ ? "| " : "") + constructor;
                for (size_t i = 0; i < fields.size(); ++i) {
                    out += lean_ ? " (x" + std::to_string(i) + " : " + type(fields[i].type) + ")"
                                 : " " + type(fields[i].type);
                }

                out += "\n";
            }
            out += lean_ ? "deriving DecidableEq, Repr\n\n" : "`;\n\n";
        }
        if (t.kind == TypeKind::Record) {
            std::string pattern = ctor(t);
            for (size_t i = 0; i < t.fields.size(); ++i) {
                pattern += " x" + std::to_string(i);
            }
            for (size_t i = 0; i < t.fields.size(); ++i) {
                out +=
                    def(t.name + "_f" + std::to_string(i), {{"x", t.name}}, type(t.fields[i].type),
                        match("x", {{pattern, "x" + std::to_string(i)}}));
                out += def(t.name + "_field_" + identifier(t.fields[i].name).substr(2),
                           {{"x", t.name}}, type(t.fields[i].type), accessor(t, i, "x"), true);
            }
            std::vector<std::string> conditions;
            for (size_t i = 0; i < t.fields.size(); ++i) {
                conditions.push_back(valid(t.fields[i].type, accessor(t, i, "x")));
            }
            out += def(t.name + "_valid", {{"x", type(id)}}, lean_ ? "Prop" : "bool",
                       conjunction(conditions));
        } else if (t.kind == TypeKind::Enum) {
            std::vector<std::pair<std::string, std::string>> cases;
            for (size_t v = 0; v < t.variants.size(); ++v) {
                std::string pattern = ctor(t, v);
                std::vector<std::string> conditions;
                const auto& fields = p_.type(t.variants[v].payload).fields;
                for (size_t i = 0; i < fields.size(); ++i) {
                    const auto name = "x" + std::to_string(i);
                    pattern += " " + name;
                    conditions.push_back(valid(fields[i].type, name));
                }
                cases.emplace_back(pattern, conjunction(conditions));
            }
            out += def(t.name + "_valid", {{"x", type(id)}}, lean_ ? "Prop" : "bool",
                       match("x", cases));
        } else {
            std::string length = lean_ ? "x.length" : "LENGTH x";
            length += t.kind == TypeKind::Array ? " = " + std::to_string(t.count)
                                                : " < 9223372036854775808";
            auto all =
                lean_ ? "(∀ a : " + type(t.element) + ", a ∈ x → " + valid(t.element, "a") + ")"
                      : app("EVERY", {lambda("a", valid(t.element, "a")), "x"});
            out += def(t.name + "_valid", {{"x", type(id)}}, lean_ ? "Prop" : "bool",
                       conjunction({length, all}));
        }
        return out;
    }
    std::string literal(TypeId id, uint64_t value) const {
        const auto& t = p_.type(id);
        if (t.kind == TypeKind::Void) {
            return unit();
        }
        if (t.kind == TypeKind::Bool) {
            return flag(value != 0);
        }
        if (t.kind != TypeKind::Integer) {
            throw Failure({}, "non-scalar executable constant");
        }
        return lean_ ? "(" + std::to_string(value) + "#" + std::to_string(t.bits) + ")"
                     : "(n2w " + std::to_string(value) + " : " + type(id) + ")";
    }
    std::string bytes_literal(TypeId id, const std::string& text) const {
        const auto element = p_.type(id).element;
        if (text.empty()) {
            return "([] : " + type(id) + ")";
        }
        std::string items;
        for (size_t i = 0; i < text.size(); ++i) {
            items += (i ? (lean_ ? ", " : "; ") : "") +
                     literal(element, static_cast<unsigned char>(text[i]));
        }
        return "[" + items + "]";
    }
    std::string integer_value(TypeId id, const std::string& value) const {
        return app(lean_ ? "Yugo.value" : "ygx_value", {flag(p_.type(id).is_signed), value});
    }
    std::string read_at(const Function& f, TypeId id, const std::string& value,
                        std::span<const cfg::Projection> path, size_t depth, uint32_t root = 0) {
        if (depth == path.size()) {
            return ok(value);
        }
        const auto& t = p_.type(id);
        const auto& part = path[depth];
        if (part.kind == cfg::ProjectionKind::Dereference) {
            return read_at(f, t.element, value, path, depth + 1, root);
        }
        if (part.kind == cfg::ProjectionKind::Field) {
            return read_at(f, t.fields.at(part.field).type, accessor(t, part.field, value), path,
                           depth + 1, root);
        }
        const auto index =
            integer_value(f.body.locals.at(part.index.value).type, local(part.index.value));
        const auto name = fresh();
        if (t.kind == TypeKind::WriteSpan) {
            const auto absolute = fresh();
            return bind(app(lean_ ? "YugoExec.spanIndex" : "ygx_span_index", {value, index}),
                        absolute,
                        bind(app(lean_ ? "YugoExec.get" : "ygx_get", {local(root), absolute}), name,
                             read_at(f, t.element, name, path, depth + 1)));
        }
        return bind(app(lean_ ? "YugoExec.get" : "ygx_get", {value, index}), name,
                    read_at(f, t.element, name, path, depth + 1));
    }
    std::string initialized(const std::string& value) const {
        return app(lean_ ? "YugoExec.initialized" : "ygx_initialized", {value});
    }
    std::string some(const std::string& value) const {
        return app(lean_ ? "some" : "SOME", {value});
    }
    std::string none(TypeId option) const {
        return "(" + std::string(lean_ ? "none : " : "NONE:") + type(option) + ")";
    }
    std::string read_out(const Function& f, const cfg::Place& place, const OutParameter& out) {
        const auto path = std::span(place.projections);
        const auto base = f.body.locals.at(place.base.value).type;
        const auto& t = p_.type(base);
        if (t.kind == TypeKind::Record && !t.fields.empty() && path.empty()) {
            std::vector<std::string> values;
            for (size_t i = 0; i < out.slots.size(); ++i) {
                values.push_back(fresh());
            }
            auto result = ok(app(ctor(t), values));
            for (size_t i = out.slots.size(); i-- > 0;) {
                result = bind(initialized(local(out.slots[i])), values[i], result);
            }
            return result;
        }
        const bool field = !path.empty() && path.front().kind == cfg::ProjectionKind::Field;
        const auto slot = out.slots.at(field ? path.front().field : 0);
        const auto element = p_.type(f.body.locals[slot].type).element;
        const auto value = fresh();
        return bind(initialized(local(slot)), value, read_at(f, element, value, path, field));
    }
    std::string read(const Function& f, const cfg::Place& raw) {
        const auto place = p_.resolve(f, raw);
        if (auto out = f.outs.find(place.base.value); out != f.outs.end()) {
            return read_out(f, place, out->second);
        }
        const auto type = f.body.locals.at(place.base.value).type;
        uint32_t root = 0;
        if (writable_view(p_.type(type).kind) &&
            std::ranges::any_of(place.projections, [](const auto& item) {
                return item.kind == cfg::ProjectionKind::SpanIndex;
            })) {
            root = p_.span_backing(f, place.base.value);
        }
        return read_at(f, type, local(place.base.value), place.projections, 0, root);
    }
    std::string write_at(const Function& f, TypeId id, const std::string& value,
                         std::span<const cfg::Projection> path, size_t depth,
                         const std::string& replacement) {
        if (depth == path.size()) {
            return ok(replacement);
        }
        const auto& t = p_.type(id);
        const auto& part = path[depth];
        if (part.kind == cfg::ProjectionKind::Dereference) {
            return write_at(f, t.element, value, path, depth + 1, replacement);
        }
        const auto updated = fresh();
        if (part.kind == cfg::ProjectionKind::Field) {
            std::vector<std::string> fields;
            for (size_t i = 0; i < t.fields.size(); ++i) {
                fields.push_back(i == part.field ? updated : accessor(t, i, value));
            }
            return bind(write_at(f, t.fields.at(part.field).type, accessor(t, part.field, value),
                                 path, depth + 1, replacement),
                        updated, ok(app(ctor(t), fields)));
        }
        const auto index =
            integer_value(f.body.locals.at(part.index.value).type, local(part.index.value));
        const auto previous = fresh();
        return bind(app(lean_ ? "YugoExec.get" : "ygx_get", {value, index}), previous,
                    bind(write_at(f, t.element, previous, path, depth + 1, replacement), updated,
                         app(lean_ ? "YugoExec.set" : "ygx_set", {value, index, updated})));
    }
    std::string write_out(const Function& f, const cfg::Place& place, const OutParameter& out,
                          const std::string& replacement, std::string tail) {
        const auto path = std::span(place.projections);
        const auto& t = p_.type(f.body.locals.at(place.base.value).type);
        if (path.empty() && t.kind == TypeKind::Record && !t.fields.empty()) {
            for (size_t i = out.slots.size(); i-- > 0;) {
                tail = let(local(out.slots[i]), some(accessor(t, i, replacement)), tail);
            }
            return tail;
        }
        const bool field = !path.empty() && path.front().kind == cfg::ProjectionKind::Field;
        const auto slot = out.slots.at(field ? path.front().field : 0);
        if (path.size() == size_t(field)) {
            return let(local(slot), some(replacement), tail);
        }
        const auto element = p_.type(f.body.locals[slot].type).element;
        const auto before = fresh(), after = fresh();
        return bind(initialized(local(slot)), before,
                    bind(write_at(f, element, before, path, field, replacement), after,
                         let(local(slot), some(after), tail)));
    }
    std::string write(const Function& f, const cfg::Place& raw, const std::string& replacement,
                      const std::string& tail) {
        const auto place = p_.resolve(f, raw);
        if (auto out = f.outs.find(place.base.value); out != f.outs.end()) {
            return write_out(f, place, out->second, replacement, tail);
        }
        const auto base = f.body.locals.at(place.base.value).type;
        const auto path = std::span(place.projections);
        const auto indexed =
            std::ranges::find(path, cfg::ProjectionKind::SpanIndex, &cfg::Projection::kind);
        if (indexed == path.end()) {
            return bind(write_at(f, base, local(place.base.value), path, 0, replacement),
                        local(place.base.value), tail);
        }
        const size_t prefix = indexed - path.begin();
        auto span_type = base;
        for (const auto& field : path.first(prefix)) {
            span_type = p_.type(span_type).fields.at(field.field).type;
        }
        const auto storage = local(p_.span_backing(f, place.base.value));
        const auto span = fresh(), index = fresh();
        const auto element = p_.type(span_type).element;
        const auto within =
            integer_value(f.body.locals.at(indexed->index.value).type, local(indexed->index.value));
        const auto rest = path.subspan(prefix + 1);
        std::string updated =
            app(lean_ ? "YugoExec.set" : "ygx_set", {storage, index, replacement});
        if (!rest.empty()) {
            const auto previous = fresh(), part = fresh();
            updated = bind(app(lean_ ? "YugoExec.get" : "ygx_get", {storage, index}), previous,
                           bind(write_at(f, element, previous, rest, 0, replacement), part,
                                app(lean_ ? "YugoExec.set" : "ygx_set", {storage, index, part})));
        }
        return bind(read_at(f, base, local(place.base.value), path.first(prefix), 0), span,
                    bind(app(lean_ ? "YugoExec.spanIndex" : "ygx_span_index", {span, within}),
                         index, bind(updated, storage, tail)));
    }
    std::string pair(const std::vector<std::string>& values, bool types = false) const {
        if (values.empty()) {
            return types ? (lean_ ? "Unit" : "unit") : unit();
        }
        std::string s = values.back();
        for (size_t i = values.size() - 1; i-- > 0;) {
            s = "(" + values[i] + (types ? (lean_ ? " × " : " # ") : ", ") + s + ")";
        }
        return s;
    }
    std::vector<TypeId> output_types(const Function& f) const {
        std::vector<TypeId> result;
        if (p_.type(f.body.result).kind != TypeKind::Void) {
            result.push_back(f.body.result);
        }
        for (auto l : f.inouts) {
            result.push_back(f.body.locals[l].type);
        }
        for (const auto& [input, backing] : f.span_inputs) {
            result.push_back(f.body.locals[backing].type);
        }
        for (const auto& [input, out] : f.outs) {
            result.push_back(out.output);
        }
        return result;
    }
    std::string output_type(const Function& f) const {
        std::vector<std::string> types;
        for (auto t : output_types(f)) {
            types.push_back(type(t));
        }
        return pair(types, true);
    }
    std::string component(std::string value, size_t index, size_t count) const {
        while (index--) {
            value = app(lean_ ? "Prod.snd" : "SND", {value});
            --count;
        }
        if (count > 1) {
            value = app(lean_ ? "Prod.fst" : "FST", {value});
        }
        return value;
    }
    TypeId parameter_type(const Function& f, uint32_t input) const {
        if (auto backing = f.span_inputs.find(input); backing != f.span_inputs.end()) {
            return f.body.locals[backing->second].type;
        }
        return f.body.parameters.at(input - 1).type;
    }
    std::vector<std::string> entry_arguments(const Function& f,
                                             std::span<const std::string> inputs) const {
        std::vector<std::string_view> by_parameter(f.body.parameters.size() + 1);
        for (size_t i = 0; i < f.inputs.size(); ++i) {
            by_parameter[f.inputs[i]] = inputs[i];
        }
        std::vector<std::string> args;
        for (auto local : f.live.at(1)) {
            if (f.empty_out_slots.contains(local)) {
                args.push_back(none(f.body.locals[local].type));
            } else if (f.region_defaults.contains(local)) {
                const auto id = f.body.locals[local].type;
                if (p_.type(id).kind == TypeKind::SubRegion) {
                    args.push_back(none(id));
                } else {
                    args.push_back(
                        app(lean_ ? "YugoExec.fixedRegion" : "ygx_fixed_region", {"0", "0"}));
                }
            } else if (f.span_inputs.contains(local)) {
                args.push_back(app(lean_ ? "YugoExec.spanRange" : "ygx_span_range",
                                   {std::string(by_parameter[local])}));
            } else if (local <= f.body.parameters.size()) {
                args.emplace_back(by_parameter[local]);
            } else {
                auto input = std::ranges::find_if(
                    f.span_inputs, [&](const auto& entry) { return entry.second == local; });
                args.emplace_back(by_parameter[input->first]);
            }
        }
        return args;
    }
    std::string binary(const Function& f, const cfg::Instruction& in) const {
        const auto a = local(in.operands.at(0).value), b = local(in.operands.at(1).value);
        const auto t = f.body.locals.at(in.operands[0].value).type;
        const auto& info = p_.type(t);
        using enum cfg::Binary;
        if (info.kind == TypeKind::Bool) {
            const char* op = nullptr;
            switch (in.binary) {
            case Equal:
                op = lean_ ? "BEq.beq" : "ygx_bool_eq";
                break;
            case NotEqual:
                op = lean_ ? "Bool.xor" : "ygx_bool_xor";
                break;
            case BitAnd:
                op = lean_ ? "Bool.and" : "ygx_bool_and";
                break;
            case BitOr:
                op = lean_ ? "Bool.or" : "ygx_bool_or";
                break;
            case BitXor:
                op = lean_ ? "Bool.xor" : "ygx_bool_xor";
                break;
            default:
                throw Failure(in.span, "unsupported Boolean operation");
            }
            return ok(app(op, {a, b}));
        }
        if (info.kind != TypeKind::Integer) {
            throw Failure(in.span, "non-scalar comparison is not lowered to a direct function");
        }
        const auto sign = flag(info.is_signed), checked = flag(in.checked);
        auto arithmetic = [&](const std::string& name, const std::string& wrap) {
            if (lean_) {
                return in.checked ? app("YugoExec.lift", {app("Yugo." + name, {sign, a, b})})
                                  : ok("(" + a + " " + wrap + " " + b + ")");
            }
            return app("ygx_" + name, {sign, checked, a, b});
        };
        switch (in.binary) {
        case Add:
            return arithmetic("add", "+");
        case Subtract:
            return arithmetic("sub", "-");
        case Multiply:
            return arithmetic("mul", "*");
        case Divide:
        case Remainder:
            return lean_ ? app("YugoExec.lift",
                               {app(in.binary == Divide ? "Yugo.div" : "Yugo.rem", {sign, a, b})})
                         : app("ygx_divrem", {flag(in.binary == Remainder), sign, a, b});
        case Equal:
        case NotEqual:
        case Less:
        case LessEqual:
        case Greater:
        case GreaterEqual: {
            const auto av = integer_value(t, a), bv = integer_value(t, b);
            std::string comparison;
            if (lean_) {
                auto op = in.binary == Equal       ? "=="
                          : in.binary == NotEqual  ? "!="
                          : in.binary == Less      ? "<"
                          : in.binary == LessEqual ? "≤"
                          : in.binary == Greater   ? ">"
                                                   : "≥";
                comparison = (in.binary == Equal || in.binary == NotEqual)
                                 ? "(" + av + " " + op + " " + bv + ")"
                                 : "(decide (" + av + " " + op + " " + bv + "))";
            } else {
                auto op = in.binary == Equal       ? "="
                          : in.binary == NotEqual  ? "<>"
                          : in.binary == Less      ? "<"
                          : in.binary == LessEqual ? "<="
                          : in.binary == Greater   ? ">"
                                                   : ">=";
                comparison = "(" + av + " " + op + " " + bv + ")";
            }
            return ok(comparison);
        }
        case BitAnd:
        case BitOr:
        case BitXor:
            return ok(lean_ ? "(" + a +
                                  (in.binary == BitAnd  ? " &&& "
                                   : in.binary == BitOr ? " ||| "
                                                        : " ^^^ ") +
                                  b + ")"
                            : app((in.binary == BitAnd  ? "word_and"
                                   : in.binary == BitOr ? "word_or"
                                                        : "word_xor"),
                                  {a, b}));
        case ShiftLeft:
        case ShiftRight: {
            auto cs = flag(p_.type(f.body.locals.at(in.operands[1].value).type).is_signed);
            if (lean_) {
                return app("YugoExec.lift",
                           {in.binary == ShiftLeft ? app("Yugo.shl", {cs, a, b})
                                                   : app("Yugo.shr", {sign, cs, a, b})});
            }
            return app("ygx_shift", {flag(in.binary == ShiftRight), sign, cs, a, b});
        }
        }
        throw Failure(in.span, "unsupported executable binary operation");
    }
    std::string region_chunk(const Function& f, uint32_t region) const {
        if (p_.type(f.body.locals[region].type).kind == TypeKind::SubRegion) {
            return app(lean_ ? "YugoExec.subRegionChunk" : "ygx_sub_region_chunk", {local(region)});
        }
        return local(region);
    }
    std::string with_region_chunk(const Function& f, uint32_t region,
                                  const std::string& chunk) const {
        if (p_.type(f.body.locals[region].type).kind == TypeKind::SubRegion) {
            return app(lean_ ? "YugoExec.subRegionWithChunk" : "ygx_sub_region_with_chunk",
                       {local(region), chunk});
        }
        return chunk;
    }
    std::string close_subregion(const Function& f, uint32_t owner, std::string tail) const {
        if (const auto parent = f.subregion_parents[owner]) {
            const auto restored =
                app(lean_ ? "YugoExec.fixedCloseSubRegion" : "ygx_fixed_close_sub_region",
                    {region_chunk(f, parent), local(owner)});
            return let(local(parent), with_region_chunk(f, parent, restored), tail);
        }
        return tail;
    }
    std::string call_region(const Function& f, const cfg::Instruction& in, std::string tail) {
        const auto model = f.region_calls.at(in.result.value);
        const auto dest = local(in.result.value);
        const auto size = std::to_string(model.size), alignment = std::to_string(model.alignment);
        if (model.op == RegionOperation::Open) {
            return let(dest,
                       app(lean_ ? "YugoExec.fixedRegion" : "ygx_fixed_region", {size, alignment}),
                       tail);
        }
        if (model.op == RegionOperation::TryOpen) {
            const auto outcome = fresh(), opened = fresh();
            const auto& t = p_.type(f.body.locals[in.result.value].type);
            const auto value =
                match(component(outcome, 0, 2),
                      {{lean_ ? "none" : "NONE", ctor(t, 0)},
                       {(lean_ ? "some " : "SOME ") + opened, app(ctor(t, 1), {opened})}});
            const auto capacity = in.operands.front().value;
            const auto requests = local(model.allocator);
            tail = let(dest, value, tail);
            tail = let(requests, component(outcome, 1, 2), tail);
            return let(
                outcome,
                app(lean_ ? "YugoExec.tryGrowableRegion" : "ygx_try_growable_region",
                    {integer_value(f.body.locals[capacity].type, local(capacity)), requests}),
                tail);
        }
        const auto place = p_.resolve(f, f.addresses.at(in.operands.front().value));
        const auto region = place.base.value;
        const auto receiver = local(region);
        const auto chunk = region_chunk(f, region);
        if (model.op == RegionOperation::Remaining) {
            return let(dest,
                       app(lean_ ? "YugoExec.fixedRemaining" : "ygx_fixed_remaining", {chunk}),
                       tail);
        }
        auto check_frozen = [&](std::string body) {
            if (f.region_defaults.empty()) {
                return body;
            }
            const auto frozen = app(lean_ ? "YugoExec.fixedFrozen" : "ygx_fixed_frozen", {chunk});
            return "(if " + frozen + " then " + trap(8) + " else " + body + ")";
        };
        if (model.op == RegionOperation::OpenSub) {
            const auto child =
                app(lean_ ? "YugoExec.fixedSubRegion" : "ygx_fixed_sub_region", {chunk});
            const auto frozen = app(lean_ ? "YugoExec.fixedFreeze" : "ygx_fixed_freeze", {chunk});
            tail = let(receiver, with_region_chunk(f, region, frozen), tail);
            return check_frozen(let(dest, child, tail));
        }
        const auto allocated = fresh();
        const auto parts = model.allocator ? 3 : 2;
        const auto fits = component(allocated, 1, parts);
        const auto payload = local(in.operands[1].value);
        if (model.op == RegionOperation::New) {
            tail = "(if " + fits + " then " + let(dest, payload, tail) + " else " + trap(8) + ")";
        } else {
            const auto& t = p_.type(f.body.locals[in.result.value].type);
            tail = let(dest,
                       "(if " + fits + " then " + app(ctor(t, 0), {payload}) + " else " +
                           app(ctor(t, 1), {payload}) + ")",
                       tail);
        }
        if (model.allocator) {
            const auto requests = local(model.allocator);
            tail = let(requests, component(allocated, 2, parts), tail);
            tail = let(receiver, component(allocated, 0, parts), tail);
            return let(allocated,
                       app(lean_ ? "YugoExec.growableAllocate" : "ygx_growable_allocate",
                           {receiver, size, alignment, requests}),
                       tail);
        }
        tail = let(receiver, with_region_chunk(f, region, component(allocated, 0, 2)), tail);
        return check_frozen(let(
            allocated,
            app(lean_ ? "YugoExec.fixedAllocate" : "ygx_fixed_allocate", {chunk, size, alignment}),
            tail));
    }
    std::string call(const Function& f, const cfg::Instruction& in, std::string tail) {
        if (!in.callee) {
            return call_region(f, in, std::move(tail));
        }
        const auto& callee = p_.functions.at(in.callee.value);
        const auto outputs = output_types(callee);
        const auto returned = fresh();
        auto offset = p_.type(callee.body.result).kind != TypeKind::Void ? 1u : 0u;
        auto out_output = outputs.size();
        auto span_output = out_output - callee.outs.size();
        for (auto out = callee.outs.rbegin(); out != callee.outs.rend(); ++out) {
            const auto actual = in.operands.at(out->first - 1).value;
            const auto pending = f.out_addresses.at(actual).pending;
            tail = let(local(pending), component(returned, --out_output, outputs.size()), tail);
        }
        for (auto span = callee.span_inputs.rbegin(); span != callee.span_inputs.rend(); ++span) {
            const auto descriptor = in.operands.at(span->first - 1).value;
            const auto backing = local(p_.span_backing(f, descriptor));
            tail = let(backing,
                       app(lean_ ? "YugoExec.writeSpan" : "ygx_write_span",
                           {backing, local(descriptor),
                            component(returned, --span_output, outputs.size())}),
                       tail);
        }
        for (size_t i = callee.inouts.size(); i-- > 0;) {
            const auto actual = in.operands.at(callee.inouts[i] - 1);
            tail = write(f, f.addresses.at(actual.value),
                         component(returned, i + offset, outputs.size()), tail);
        }
        if (offset && in.result) {
            auto value = component(returned, 0, outputs.size());
            if (const auto source = callee.returned_span_input;
                source && callee.span_inputs.contains(source)) {
                const auto parent = local(in.operands.at(source - 1).value);
                auto shift = [&](std::string range) {
                    return app(lean_ ? "YugoExec.shiftSpan" : "ygx_shift_span", {parent, range});
                };
                value = p_.type(callee.body.result).kind == TypeKind::SpanPair
                            ? pair({shift(component(value, 0, 2)), shift(component(value, 1, 2))})
                            : shift(value);
            }
            tail = let(local(in.result.value), value, tail);
        }
        std::vector<std::string> args{"n"};
        std::vector<std::pair<std::string, std::string>> reads;
        for (auto input : callee.inputs) {
            auto actual = in.operands[input - 1];
            if (callee.span_inputs.contains(input)) {
                args.push_back(app(lean_ ? "YugoExec.spanContents" : "ygx_span_contents",
                                   {local(p_.span_backing(f, actual.value)), local(actual.value)}));
            } else if (callee.body.parameters[input - 1].convention == cfg::Convention::Owned) {
                args.push_back(local(actual.value));
            } else {
                const auto name = fresh();
                reads.emplace_back(name, read(f, f.addresses.at(actual.value)));
                args.push_back(name);
            }
        }
        std::string invocation;
        if (auto found = recursive_calls_.find(callee.name); found != recursive_calls_.end()) {
            const auto entry = entry_arguments(callee, std::span(args).subspan(1));
            invocation = app(found->second, {app(block_ctor(callee, 1), entry)});
        } else {
            invocation = app(callee.name, args);
        }
        tail = bind(invocation, returned, tail);
        for (size_t i = reads.size(); i-- > 0;) {
            tail = bind(reads[i].second, reads[i].first, tail);
        }
        return tail;
    }
    std::string raw_expression(const Function& f, const cfg::Instruction& in, TypeId dest) {
        using enum cfg::RawOp;
        auto first = local(in.operands.at(0).value);
        auto index = [&](size_t i) {
            const auto id = in.operands.at(i).value;
            return integer_value(f.body.locals.at(id).type, local(id));
        };
        auto count = [&](const char* name) {
            auto n = app(name, {first});
            return ok(lean_ ? app("BitVec.ofNat", {std::to_string(p_.type(dest).bits), n})
                            : "(" + app("n2w", {n}) + " : " + type(dest) + ")");
        };
        switch (in.raw) {
        case SliceRead:
            return app(lean_ ? "YugoExec.sliceRead" : "ygx_slice_read",
                       {first, index(1), index(2)});
        case LoadBe:
        case LoadLe: {
            auto big = flag(in.raw == LoadBe);
            if (lean_) {
                return app("YugoExec.loadBytes",
                           {std::to_string(p_.type(dest).bits), big, first, index(1)});
            }
            return "(" + app("ygx_load_bytes", {big, first, index(1)}) + " : " +
                   result(type(dest)) + ")";
        }
        case CountOnes:
            return count(lean_ ? "YugoExec.countOnes" : "bit_count");
        case LeadingZeros:
            return count(lean_ ? "YugoExec.leadingZeros" : "ygx_leading_zeros");
        case TrailingZeros:
            return count(lean_ ? "YugoExec.trailingZeros" : "ygx_trailing_zeros");
        case ReverseBits:
            return ok(app(lean_ ? "BitVec.reverse" : "word_reverse", {first}));
        case ByteSwap:
            return ok(app(lean_ ? "YugoExec.byteSwap" : "ygx_byte_swap", {first}));
        case RotateLeft:
        case RotateRight: {
            // Widths are powers of two, so the low bits of a negative Int give
            // exactly the same rotation as reducing the signed count modulo width.
            const bool left = in.raw == RotateLeft;
            auto amount = app(lean_ ? "BitVec.toNat" : "w2n", {local(in.operands.at(1).value)});
            return ok(app(lean_ ? (left ? "BitVec.rotateLeft" : "BitVec.rotateRight")
                                : (left ? "word_rol" : "word_ror"),
                          {first, amount}));
        }
        default:
            throw Failure(in.span, "unsupported executable raw instruction");
        }
    }
    std::string instruction(const Function& f, const cfg::Instruction& in, std::string tail) {
        auto operand = [&](size_t i) { return local(in.operands.at(i).value); };
        auto operand_type = [&](size_t i) {
            return f.body.locals.at(in.operands.at(i).value).type;
        };
        auto dest = in.result ? f.body.locals.at(in.result.value).type : TypeId{};
        std::string expression;
        using enum cfg::Op;
        switch (in.op) {
        case Constant:
            expression = ok(p_.type(dest).kind == TypeKind::Bytes ? bytes_literal(dest, in.text)
                                                                  : literal(dest, in.integer));
            break;
        case Move:
            if (p_.type(dest).kind == TypeKind::SubRegion) {
                const auto owner = local(p_.resolve(f, in.place).base.value);
                return let(local(in.result.value), owner, let(owner, none(dest), tail));
            }
            [[fallthrough]];
        case Load:
            if (p_.type(dest).kind == TypeKind::Allocator) {
                return tail;
            }
            expression = read(f, in.place);
            break;
        case Store:
            if (p_.type(operand_type(0)).kind == TypeKind::Allocator) {
                return tail;
            }
            if (p_.type(operand_type(0)).kind == TypeKind::SubRegion) {
                const auto owner = p_.resolve(f, in.place).base.value;
                tail = let(operand(0), none(operand_type(0)), tail);
                return close_subregion(f, owner, let(local(owner), operand(0), tail));
            }
            return write(f, in.place, operand(0), tail);
        case SpanReborrow:
            expression = read(f, in.place);
            break;
        case SpanCount: {
            const auto span = fresh();
            const auto kind = p_.type(p_.place_type(f, in.place)).kind;
            const auto count = kind == TypeKind::WriteSpan
                                   ? (lean_ ? "YugoExec.spanRangeCount" : "ygx_span_range_count")
                                   : (lean_ ? "YugoExec.spanCount" : "ygx_span_count");
            expression = bind(read(f, in.place), span, ok(app(count, {span})));
            break;
        }
        case SpanFromArray: {
            expression = read(f, f.addresses.at(in.operands.front().value));
            if (p_.type(dest).kind == TypeKind::WriteSpan) {
                const auto array = fresh();
                expression =
                    bind(expression, array,
                         ok(app(lean_ ? "YugoExec.spanRange" : "ygx_span_range", {array})));
            }
            break;
        }
        case SpanSplit:
            expression = app(lean_ ? "YugoExec.splitSpan" : "ygx_split_span",
                             {operand(0), integer_value(operand_type(1), operand(1))});
            break;
        case SpanReadOnly:
            expression =
                ok(app(lean_ ? "YugoExec.spanContents" : "ygx_span_contents",
                       {local(p_.span_backing(f, in.operands.front().value)), operand(0)}));
            break;
        case Raw:
            expression = raw_expression(f, in, dest);
            break;
        case Address:
            if (p_.type(p_.place_type(f, in.place)).kind == TypeKind::Allocator) {
                return tail;
            }
            return bind(read(f, in.place), fresh(), tail);
        case OutAddress:
            return tail;
        case OutCommit: {
            auto value = fresh();
            return bind(initialized(operand(0)), value, write(f, in.place, value, tail));
        }
        case Drop:
            if (!f.subregion_parents.empty() && f.subregion_parents.at(in.place.base.value)) {
                const auto owner = in.place.base.value;
                return close_subregion(f, owner,
                                       let(local(owner), none(f.body.locals[owner].type), tail));
            }
            if (auto out = f.outs.find(in.place.base.value); out != f.outs.end()) {
                const auto& slots = out->second.slots;
                if (!in.place.projections.empty()) {
                    auto slot = slots.at(in.place.projections.front().field);
                    return let(local(slot), none(f.body.locals[slot].type), tail);
                }
                for (auto slot : slots) {
                    tail = let(local(slot), none(f.body.locals[slot].type), tail);
                }
            }
            return tail;
        case Assert:
            return "(if " + operand(0) + " then " + tail + " else " + trap(6) + ")";
        case Trap:
            return trap(8);
        case Call:
            return call(f, in, std::move(tail));
        case Binary:
            expression = binary(f, in);
            break;
        case Unary: {
            const auto& t = p_.type(operand_type(0));
            if (t.kind == TypeKind::Bool) {
                expression = ok(app(lean_ ? "Bool.not" : "ygx_bool_not", {operand(0)}));
            } else if (in.unary == cfg::Unary::Complement || in.unary == cfg::Unary::Not) {
                expression =
                    ok(lean_ ? "(~~~" + operand(0) + ")" : app("word_1comp", {operand(0)}));
            } else if (lean_) {
                expression = in.checked ? app("YugoExec.lift",
                                              {app("Yugo.neg", {flag(t.is_signed), operand(0)})})
                                        : ok("(-" + operand(0) + ")");
            } else {
                expression = app("ygx_neg", {flag(t.is_signed), flag(in.checked), operand(0)});
            }
            break;
        }
        case Cast: {
            const auto& from = p_.type(operand_type(0));
            const auto& to = p_.type(dest);
            if (from.kind != TypeKind::Integer || to.kind != TypeKind::Integer) {
                throw Failure(in.span, "only integer casts are exportable");
            }
            if (lean_) {
                expression =
                    in.checked ? app("YugoExec.lift",
                                     {app("Yugo.convert", {flag(from.is_signed), flag(to.is_signed),
                                                           std::to_string(to.bits), operand(0)})})
                               : ok(app("Yugo.truncate", {flag(from.is_signed),
                                                          std::to_string(to.bits), operand(0)}));
            } else {
                std::vector<std::string> args{flag(from.is_signed), flag(to.is_signed),
                                              flag(in.checked)};
                args.push_back(operand(0));
                expression = app("ygx_cast", args);
                expression = "(" + expression + " : " + result(type(dest)) + ")";
            }
            break;
        }
        case Construct:
        case Variant: {
            const auto& t = p_.type(dest);
            std::vector<std::string> args;
            for (auto v : in.operands) {
                args.push_back(local(v.value));
            }
            if (t.kind == TypeKind::Array) {
                std::string list = "[]";
                for (size_t i = args.size(); i-- > 0;) {
                    list = "(" + args[i] + " :: " + list + ")";
                }
                expression = ok(list);
            } else if (t.kind == TypeKind::SpanPair) {
                expression = ok(pair(args));
            } else {
                expression = ok(app(ctor(t, in.variant), args));
            }
            break;
        }
        case ArrayRepeat:
            expression =
                ok(app(lean_ ? "List.replicate" : "REPLICATE",
                       std::vector<std::string>{std::to_string(p_.type(dest).count), operand(0)}));
            break;
        case Tag:
        case PlaceTag:
        case ExtractPayload: {
            const auto id = in.op == PlaceTag ? p_.place_type(f, in.place) : operand_type(0);
            const auto& t = p_.type(id);
            const auto subject = in.op == PlaceTag ? fresh() : operand(0);
            std::vector<std::pair<std::string, std::string>> cases;
            for (size_t v = 0; v < t.variants.size(); ++v) {
                std::string pattern = ctor(t, v);
                std::vector<std::string> values;
                const auto& payload = p_.type(t.variants[v].payload);
                for (size_t i = 0; i < payload.fields.size(); ++i) {
                    values.push_back("x" + std::to_string(i));
                    pattern += " " + values.back();
                }
                auto value = in.op == ExtractPayload
                                 ? (v == in.variant ? ok(app(ctor(payload), values)) : trap(7))
                                 : ok(literal(dest, v));
                cases.emplace_back(pattern, value);
            }
            expression = match(subject, cases);
            if (in.op == PlaceTag) {
                expression = bind(read(f, in.place), subject, expression);
            }
            break;
        }
        case Unpack: {
            const auto& t = p_.type(operand_type(0));
            for (size_t i = in.outputs.size(); i-- > 0;) {
                tail = let(local(in.outputs[i].value), accessor(t, i, operand(0)), tail);
            }
            return tail;
        }
        default:
            throw Failure(in.span, "unsupported executable instruction");
        }
        return bind(expression, in.result ? local(in.result.value) : fresh(), tail);
    }
    std::string block_ctor(const Function& f, uint32_t b) const {
        return f.name + (lean_ ? "_state.b" : "_b") + std::to_string(b);
    }
    std::string edge(const Function& f, uint32_t b) const {
        std::vector<std::string> args;
        for (auto l : f.live.at(b)) {
            args.push_back(local(l));
        }
        if (auto found = recursive_calls_.find(f.name); found != recursive_calls_.end()) {
            return app(found->second, {app(block_ctor(f, b), args)});
        }
        if (lean_ && !recursive_equations_) {
            return app("recur", {app(block_ctor(f, b), args)});
        }
        return app(f.name + "_eval", {"n", app(block_ctor(f, b), args)});
    }
    std::string finish_return(const Function& f, const cfg::Terminator& term) {
        std::vector<std::string> values;
        if (p_.type(f.body.result).kind != TypeKind::Void) {
            values.push_back(local(term.value.value));
        }
        for (auto l : f.inouts) {
            values.push_back(local(l));
        }
        for (const auto& [input, backing] : f.span_inputs) {
            values.push_back(local(backing));
        }
        std::string failed;
        if (f.fallible_out) {
            auto absent = values;
            for (const auto& [input, out] : f.outs) {
                absent.push_back(none(out.output));
            }
            failed = ok(pair(absent));
        }
        std::vector<std::pair<uint32_t, std::string>> live_outs;
        for (const auto& [input, out] : f.outs) {
            live_outs.emplace_back(input, fresh());
            values.push_back(some(live_outs.back().second));
        }
        auto success = ok(pair(values));
        for (auto out = live_outs.rbegin(); out != live_outs.rend(); ++out) {
            auto place = cfg::Place{cfg::LocalId{out->first}, {}};
            success = bind(read_out(f, place, f.outs.at(out->first)), out->second, success);
        }
        if (f.fallible_out) {
            const auto& t = p_.type(f.body.result);
            std::vector<std::pair<std::string, std::string>> cases;
            for (size_t v = 0; v < t.variants.size(); ++v) {
                auto pattern = ctor(t, v);
                for (size_t i = 0; i < p_.type(t.variants[v].payload).fields.size(); ++i) {
                    pattern += " _";
                }
                cases.emplace_back(std::move(pattern), flag(v == 0));
            }
            const auto succeeds = match(local(term.value.value), cases);
            return "(if " + succeeds + " then " + success + " else " + failed + ")";
        }
        return success;
    }
    std::string block(const Function& f, uint32_t b) {
        const auto& body = f.body.blocks[b];
        const auto& term = body.terminator;
        std::string out;
        switch (term.kind) {
        case cfg::TermKind::Jump:
            out = edge(f, term.first.value);
            break;
        case cfg::TermKind::Branch:
            out = "(if " + local(term.value.value) + " then " + edge(f, term.first.value) +
                  " else " + edge(f, term.second.value) + ")";
            break;
        case cfg::TermKind::Return:
            out = finish_return(f, term);
            break;
        default:
            out = trap(9);
            break;
        }
        for (size_t i = body.instructions.size(); i-- > 0;) {
            out = instruction(f, body.instructions[i], std::move(out));
        }
        return out;
    }
    std::string loop_name(const Function& f, uint32_t block) const {
        auto it = std::find(f.loops.begin(), f.loops.end(), block);
        return f.interface_name + "_loop_" + std::to_string(it - f.loops.begin() + 1);
    }
    std::string completion_interface(const Function& f, uint32_t first_line,
                                     bool declarations = true, bool equations = true) const {
        const auto eval = f.name + "_eval";
        const auto runs = lean_ ? "YugoExec.Runs" : "ygx_runs";
        const auto proposition = lean_ ? "Prop" : "bool";
        const auto output = output_type(f);
        std::vector<std::pair<std::string, std::string>> params;
        std::vector<std::string> args;
        std::set<std::string> parameter_names;
        for (auto input : f.inputs) {
            auto name = identifier(f.body.parameters[input - 1].name);
            if (name == "y_" || !parameter_names.insert(name).second) {
                name += "_arg_" + std::to_string(input);
            }
            params.emplace_back(name, type(parameter_type(f, input)));
            args.push_back(name);
        }
        auto fuel_params = params;
        fuel_params.insert(fuel_params.begin(), {"fuel", lean_ ? "Nat" : "num"});
        auto fuel_args = args;
        fuel_args.insert(fuel_args.begin(), "fuel");
        std::string out;
        if (declarations) {
            out = def(f.interface_name, fuel_params, result(output), app(f.name, fuel_args));
            report_.source_map.push_back({f.name, 0, 0, f.body.span, first_line});
        }
        size_t mapped_bytes = 0;
        uint32_t mapped_line = first_line;
        auto map_rule = [&](uint32_t block) {
            mapped_line += uint32_t(std::count(out.begin() + mapped_bytes, out.end(), '\n'));
            mapped_bytes = out.size();
            report_.source_map.push_back(
                {f.name, block, 0, f.body.blocks[block].terminator.span, mapped_line});
        };
        auto check_size = [&] {
            if (out.size() > options_.bytes) {
                throw Failure(f.body.span, "proof interface byte budget exhausted", "E0900");
            }
        };
        if (declarations) {
            out +=
                def(f.interface_name + "_valid", params, proposition, app(f.name + "_valid", args));
            params.emplace_back("result", output);
            fuel_args[0] = "n";
            out += def(f.interface_name + "_runs", params, proposition,
                       app(runs, {lambda("n", app(f.name, fuel_args)), "result"}), true);
            for (auto b : f.loops) {
                params.clear();
                std::map<uint32_t, std::string> names;
                std::set<std::string> used;
                for (auto l : f.loop_parameters.at(b)) {
                    auto name = identifier(f.body.locals[l].name);
                    if (name == "y_" || !used.insert(name).second) {
                        name += "_local_" + std::to_string(l);
                    }
                    names[l] = name;
                    params.emplace_back(name, type(f.body.locals[l].type));
                }
                args.clear();
                for (auto l : f.live.at(b)) {
                    args.push_back(names.at(l));
                }
                params.emplace_back("result", output);
                out += def(loop_name(f, b), params, proposition,
                           app(runs, {lambda("n", app(eval, {"n", app(block_ctor(f, b), args)})),
                                      "result"}),
                           true);
                check_size();
            }
        }
        if (!equations) {
            return out;
        }
        auto block_rule = [&](uint32_t b) {
            return f.name + "_block_" + std::to_string(b) + "_runs";
        };
        std::string approx_rules = eval + "_approx";
        std::string mono_tactic = "    first | apply YugoExec.monotone_of_approx\n"
                                  "          | intro x; apply YugoExec.monotone_of_approx\n"
                                  "    intro n m le\n"
                                  "    repeat' first\n"
                                  "      | yugo_exec_refl\n"
                                  "      | yugo_exec_apply " +
                                  eval + " using " + eval + "_approx; exact le\n";
        for (auto d : f.dependencies) {
            const auto& callee = p_.functions[d.value];
            approx_rules += ", " + callee.name + "_approx";
            mono_tactic += "      | yugo_exec_apply " + callee.name + " using " + callee.name +
                           "_approx; exact le\n";
        }
        mono_tactic += "      | yugo_exec_apply YugoExec.bind using YugoExec.approx_bind\n"
                       "      | intro x\n      | split";
        for (auto b : f.blocks) {
            map_rule(b);
            std::string binders;
            args.clear();
            for (auto l : f.live.at(b)) {
                args.push_back(local(l));
                binders += " (" + local(l) + " : " + type(f.body.locals[l].type) + ")";
            }
            const auto state = app(block_ctor(f, b), args);
            if (lean_) {
                const auto equation = recursive_equations_ ? eval + "_b" + std::to_string(b)
                                                           : eval + "_succ, " + eval + "_step";
                out += "private def " + block_rule(b) + binders + " (result : " + output +
                       ") := by\n  have h := YugoExec.runs_succ (fun n => " + eval + " n " + state +
                       ") result " +
                       (recursive_equations_ ? "(by simp [" + eval + "_zero])" : "rfl") +
                       "\n  simp only [" + equation +
                       "] at h\n  simp (config := { failIfUnchanged := false }) (disch :=\n" +
                       mono_tactic +
                       ") only [YugoExec.runs_const, YugoExec.runs_bind, YugoExec.runs_if] at h\n"
                       "  exact h\n\n";
            } else {
                const auto equations = eval + (recursive_equations_ ? "_equations" : "_def");
                out += "val " + block_rule(b) + " = YugoExecMono.completion " + equations + " [" +
                       approx_rules + "] ``\\n. " + eval + " n " + state + "`` ``result:" + output +
                       "``;\n\n";
            }
            check_size();
        }
        std::string expand, fold;
        for (auto b : f.blocks) {
            if (std::find(f.loops.begin(), f.loops.end(), b) == f.loops.end()) {
                expand += (expand.empty() ? "" : ", ") + block_rule(b);
            }
        }
        auto fold_rule = [&](const std::string& name) {
            fold +=
                std::string(fold.empty() ? "" : ", ") + (lean_ ? "← " : "GSYM ") + name + "_def";
        };
        for (auto b : f.loops) {
            fold_rule(loop_name(f, b));
        }
        for (auto d : f.dependencies) {
            fold_rule(p_.functions[d.value].interface_name + "_runs");
        }
        std::set<TypeId> seen_types;
        std::set<std::string> field_rules;
        std::vector<TypeId> pending_types;
        for (const auto& l : f.body.locals) {
            pending_types.push_back(l.type);
        }
        while (!pending_types.empty()) {
            const auto id = pending_types.back();
            pending_types.pop_back();
            if (!id || !seen_types.insert(id).second) {
                continue;
            }
            const auto& t = p_.type(id);
            pending_types.push_back(t.element);
            for (const auto& v : t.variants) {
                pending_types.push_back(v.payload);
            }
            if (t.kind == TypeKind::Record) {
                for (const auto& field : t.fields) {
                    field_rules.insert(t.name + "_field_" + identifier(field.name).substr(2));
                    pending_types.push_back(field.type);
                }
            }
        }
        for (const auto& rule : field_rules) {
            fold_rule(rule);
        }
        auto public_rule = [&](uint32_t b, bool entry) {
            map_rule(b);
            const auto name = entry ? f.interface_name + "_runs" : loop_name(f, b);
            const auto& locals = entry ? f.inputs : f.loop_parameters.at(b);
            std::string binders;
            args.clear();
            for (auto l : locals) {
                args.push_back(local(l));
                binders += " (" + local(l) + " : " +
                           type(entry ? parameter_type(f, l) : f.body.locals[l].type) + ")";
            }
            args.push_back("result");
            const auto lhs = app(name, args);
            if (lean_) {
                if (entry) {
                    args = entry_arguments(f, std::span(args).first(locals.size()));
                } else {
                    args.clear();
                    for (auto l : f.live.at(b)) {
                        args.push_back(local(l));
                    }
                }
                args.push_back("result");
                out += "private def " + name + "_eq_proof" + binders + " (result : " + output +
                       ") := by\n  have h := " + app(block_rule(b), args) +
                       "\n  conv at h =>\n    rhs\n    simp only [" + expand + "]\n  change (" +
                       lhs + " ↔ _) at h\n";
                if (!fold.empty()) {
                    out += "  simp (config := { failIfUnchanged := false }) only [" + fold +
                           "] at h\n";
                }
                out += "  exact h\n\n";
                args.clear();
                for (auto l : locals) {
                    args.push_back(local(l));
                }
                args.push_back("result");
                const auto proof = app(name + "_eq_proof", args);
                out += "theorem " + name + "_eq" + binders + " (result : " + output +
                       ") : yugo_exec_type% " + proof + " := " + proof + "\n\n";
            } else {
                const std::string finish = entry && (!f.span_inputs.empty() || !f.outs.empty() ||
                                                     !f.region_defaults.empty())
                                               ? "finish_entry"
                                               : "finish";
                out += "val " + name + "_eq = save_thm (\"" + name + "_eq\", YugoExecMono." +
                       finish + " ``" + lhs + "`` [" + name + "_def, " + f.name +
                       "_def] (CONV_RULE (RHS_CONV (SIMP_CONV bool_ss [" + expand + "])) " +
                       block_rule(b) + ") [" + fold + "]);\n\n";
            }
            check_size();
        };
        public_rule(1, true);
        for (auto b : f.loops) {
            public_rule(b, false);
        }
        return out;
    }
    std::string state_declaration(const Function& f) const {
        const auto state = f.name + "_state";
        std::string out =
            lean_ ? "inductive " + state + " where\n" : "val _ = Datatype `" + state + " =\n";
        for (size_t k = 0; k < f.blocks.size(); ++k) {
            const auto b = f.blocks[k];
            const auto& live = f.live.at(b);
            out += (k || lean_ ? "| " : "") + (lean_ ? "b" + std::to_string(b) : block_ctor(f, b));
            for (size_t i = 0; i < live.size(); ++i) {
                const auto ty = type(f.body.locals[live[i]].type);
                out += lean_ ? " (" + local(live[i]) + " : " + ty + ")" : " " + ty;
            }

            out += "\n";
        }
        return out + (lean_ ? "\n" : "`;\n\n");
    }
    std::string function_entry(const Function& f) const {
        std::vector<std::pair<std::string, std::string>> params{{"fuel", lean_ ? "Nat" : "num"}};
        std::vector<std::string> inputs, conditions;
        for (auto input : f.inputs) {
            const auto kind = parameter_type(f, input);
            inputs.push_back(local(input));
            params.emplace_back(inputs.back(), type(kind));
            conditions.push_back(valid(kind, inputs.back()));
        }
        const auto entry = entry_arguments(f, inputs);
        auto out = def(f.name, params, result(output_type(f)),
                       app(f.name + "_eval", {"fuel", app(block_ctor(f, 1), entry)}));
        params.erase(params.begin());
        return out +
               def(f.name + "_valid", params, lean_ ? "Prop" : "bool", conjunction(conditions));
    }
    void recursive_component(const std::vector<cfg::FunctionId>& members) {
        const auto name = module(p_.functions[members.front().value]);
        const auto group = name + "_fuel";
        const std::string nat = lean_ ? "Nat" : "num";
        std::vector<std::string> imports{"YugoTypes"};
        std::set<std::string> external_approximations;
        for (auto id : members) {
            const auto& f = p_.functions[id.value];
            for (auto dependency : f.dependencies) {
                const auto& callee = p_.functions[dependency.value];
                if (callee.component != f.component) {
                    external_approximations.insert(callee.name);
                    const auto dependency_module = module(callee);
                    if (std::find(imports.begin(), imports.end(), dependency_module) ==
                        imports.end()) {
                        imports.push_back(dependency_module);
                    }
                }
            }
        }
        std::string out = header(name, imports);
        auto check_size = [&] {
            if (out.size() > options_.bytes - bytes_) {
                throw Failure({}, "recursive proof component exceeds the byte budget", "E0900");
            }
        };
        size_t mapped_bytes = 0;
        uint32_t next_line = 1;
        auto line = [&] {
            next_line += uint32_t(std::count(out.begin() + mapped_bytes, out.end(), '\n'));
            mapped_bytes = out.size();
            return next_line;
        };
        std::vector<std::string> evaluator_types, base, steps;
        for (size_t i = 0; i < members.size(); ++i) {
            const auto& f = p_.functions[members[i].value];
            const auto type =
                "(" + f.name + "_state " + (lean_ ? "→ " : "-> ") + result(output_type(f)) + ")";
            evaluator_types.push_back(type);
            base.push_back(lambda("s", exhausted()));
            steps.push_back(app(f.name + "_step", {"n", "previous"}));
            out += state_declaration(f);
            recursive_calls_.emplace(f.name, component("previous", i, members.size()));
            check_size();
        }
        const auto group_type = pair(evaluator_types, true);
        for (auto id : members) {
            const auto& f = p_.functions[id.value];
            temporary_ = 0;
            std::vector<std::pair<std::string, std::string>> cases;
            const auto first_line = line() + 2;
            uint32_t case_line = first_line;
            for (auto b : f.blocks) {
                auto pattern = block_ctor(f, b);
                for (auto l : f.live.at(b)) {
                    pattern += " " + local(l);
                }
                const auto& source = f.body.blocks[b];
                for (uint32_t i = 0; i < source.instructions.size(); ++i) {
                    report_.source_map.push_back(
                        {f.name, b, i, source.instructions[i].span, case_line});
                }
                report_.source_map.push_back({f.name, b, uint32_t(source.instructions.size()),
                                              source.terminator.span, case_line});
                auto body = block(f, b);
                case_line += uint32_t(std::count(body.begin(), body.end(), '\n') + 1);
                cases.emplace_back(std::move(pattern), std::move(body));
            }
            out += def(f.name + "_step",
                       {{"n", nat}, {"previous", group_type}, {"s", f.name + "_state"}},
                       result(output_type(f)), match("s", cases));
            check_size();
        }
        recursive_calls_.clear();
        if (lean_) {
            out += def(group, {{"fuel", nat}}, group_type,
                       "Nat.rec " + pair(base) + " (fun n previous => " + pair(steps) + ") fuel");
        } else {
            out += "val " + group + "_def = Define `(" + group + " 0 : " + group_type + " = " +
                   pair(base) + ") /\\ (" + group + " (SUC n) = let previous = " + group +
                   " n in " + pair(steps) + ")`;\n\n";
        }
        std::string wrapper_rules;
        for (size_t i = 0; i < members.size(); ++i) {
            const auto& f = p_.functions[members[i].value];
            out += def(f.name + "_eval", {{"fuel", nat}, {"s", f.name + "_state"}},
                       result(output_type(f)),
                       app(component(app(group, {"fuel"}), i, members.size()), {"s"}));
            out += function_entry(f);
            wrapper_rules += ", " + f.name + "_eval_def, " + f.name + "_def";
        }
        recursive_equations_ = true;
        std::string equations;
        for (auto id : members) {
            const auto& f = p_.functions[id.value];
            const auto eval = f.name + "_eval";
            const auto term = eval + " 0 s = " + exhausted();
            if (lean_) {
                out += "theorem " + eval + "_zero (s : " + f.name + "_state) : " + term +
                       " := rfl\n\n";
                equations += ", " + eval + "_zero";
            } else {
                out += "val " + eval + "_zero = prove (``!s:" + f.name + "_state. " + term +
                       "``, simp [" + group + "_def, " + eval + "_def]);\n\n";
            }
            std::string member_equations = eval + "_zero";
            for (auto b : f.blocks) {
                const auto equation = eval + "_b" + std::to_string(b);
                std::vector<std::string> args;
                std::string binders;
                for (auto l : f.live.at(b)) {
                    const auto v = local(l);
                    args.push_back(v);
                    binders += " (" + v + (lean_ ? " : " : ":") + type(f.body.locals[l].type) + ")";
                }
                const auto lhs =
                    app(eval, {lean_ ? "n + 1" : "SUC n", app(block_ctor(f, b), args)});
                temporary_ = 0;
                const auto rhs = block(f, b);
                if (lean_) {
                    out += "theorem " + equation + " (n : Nat)" + binders + " :\n  " + lhs +
                           " =\n  " + rhs + " := rfl\n\n";
                    equations += ", " + equation;
                } else {
                    out += "val " + equation + " = prove (``!(n:num)" + binders + ". " + lhs +
                           " =\n  " + rhs + "``,\n  simp [" + group + "_def, " + f.name +
                           "_step_def, LET_DEF" + wrapper_rules + "]);\n\n";
                    member_equations += ", " + equation;
                }
                check_size();
            }
            if (!lean_) {
                out += "val " + eval + "_equations = save_thm (\"" + eval +
                       "_equations\", LIST_CONJ [" + member_equations + "]);\n\n";
                equations += ", " + eval + "_equations";
            }
        }
        out +=
            component_approximation(members, group, equations.substr(2), external_approximations);
        for (auto id : members) {
            const auto& f = p_.functions[id.value];
            out += function_approximation(f);
            out += completion_interface(f, line(), true, false);
            check_size();
        }
        for (auto id : members) {
            out += completion_interface(p_.functions[id.value], line(), false, true);
            check_size();
        }
        recursive_equations_ = false;
        out += footer();
        const auto digest = sha256_hex(out);
        for (auto id : members) {
            record_symbol(p_.functions[id.value], digest);
        }
        add(file(name), std::move(out));
    }
    std::string component_approximation(const std::vector<cfg::FunctionId>& members,
                                        const std::string& group, const std::string& equations,
                                        const std::set<std::string>& external) const {
        std::vector<std::string> claims;
        const std::string approx = lean_ ? "YugoExec.Approx" : "ygx_approx";
        for (auto id : members) {
            const auto& f = p_.functions[id.value];
            claims.push_back("(" + std::string(lean_ ? "∀ s : " : "!s:") + f.name + "_state" +
                             (lean_ ? ", " : ". ") +
                             app(approx, {app(f.name + "_eval", {"n", "s"}),
                                          app(f.name + "_eval", {"m", "s"})}) +
                             ")");
        }
        const auto name = group + "_approx";
        std::string out;
        if (lean_) {
            out = "theorem " + name + " (n m : Nat) (h : n ≤ m) :\n  " + conjunction(claims) +
                  " := by\n"
                  "  induction n generalizing m with\n"
                  "  | zero => simp [" +
                  equations +
                  ", YugoExec.Approx]\n"
                  "  | succ n ih =>\n"
                  "    cases m with\n"
                  "    | zero => omega\n"
                  "    | succ m =>\n"
                  "      have previous := ih m (Nat.le_of_succ_le_succ h)\n";
            if (members.size() > 1) {
                out += "      refine ⟨?_";
                for (size_t i = 1; i < members.size(); ++i) {
                    out += ", ?_";
                }
                out += "⟩\n";
            }
            out += "      all_goals intro s; cases s <;> simp only [" + equations +
                   "]\n"
                   "      all_goals\n"
                   "        repeat' first\n"
                   "          | yugo_exec_refl\n";
            for (size_t i = 0; i < members.size(); ++i) {
                auto rule = std::string("previous");
                if (members.size() > 1) {
                    for (size_t j = 0; j < i; ++j) {
                        rule += ".2";
                    }
                    if (i + 1 < members.size()) {
                        rule += ".1";
                    }
                }
                out += "          | apply " + rule + "\n";
            }
            for (const auto& callee : external) {
                out += "          | yugo_exec_apply " + callee + " using " + callee +
                       "_approx; exact Nat.le_of_succ_le_succ h\n";
            }
            out += "          | yugo_exec_apply YugoExec.bind using YugoExec.approx_bind\n"
                   "          | intro x\n"
                   "          | split\n\n";
            for (size_t i = 0; i < members.size(); ++i) {
                const auto& f = p_.functions[members[i].value];
                auto rule = "(" + name + " n m h)";
                for (size_t j = 0; j < i; ++j) {
                    rule += ".2";
                }
                if (i + 1 < members.size()) {
                    rule += ".1";
                }
                out += "theorem " + f.name + "_eval_approx (n m : Nat) (h : n ≤ m) (s : " + f.name +
                       "_state) :\n  YugoExec.Approx (" + f.name + "_eval n s) (" + f.name +
                       "_eval m s) := " + rule + " s\n\n";
            }
        } else {
            std::string rules, wrappers;
            for (auto id : members) {
                wrappers += ", " + p_.functions[id.value].name + "_def";
            }
            for (const auto& callee : external) {
                rules += (rules.empty() ? "" : ", ") + callee + "_approx";
            }
            out = "val " + name + " = store_thm (\"" + name +
                  "\",\n"
                  "  ``!(n:num) m. n <= m ==> " +
                  conjunction(claims) +
                  "``,\n"
                  "  Induct_on `n` >- simp [" +
                  equations +
                  ", ygx_approx_def] >>\n"
                  "  Cases_on `m` >- simp [] >>\n"
                  "  PURE_REWRITE_TAC [arithmeticTheory.LESS_EQ_MONO] >> rpt strip_tac >>\n"
                  "  Cases_on `s` >> PURE_REWRITE_TAC [" +
                  equations + wrappers +
                  "] >>\n"
                  "  YugoExecMono.group_tac [" +
                  rules + "]);\n\n";
            for (auto id : members) {
                const auto& f = p_.functions[id.value];
                const auto eval = f.name + "_eval";
                out += "val " + eval + "_approx = store_thm (\"" + eval +
                       "_approx\",\n"
                       "  ``!(n:num) m s. n <= m ==> ygx_approx (" +
                       eval + " n s) (" + eval + " m s)``, metis_tac [" + name + "]);\n\n";
            }
        }
        return out;
    }
    void function(const Function& f) {
        temporary_ = 0;
        std::vector<std::string> dependencies{"YugoTypes"};
        for (auto dep : f.dependencies) {
            const auto name = module(p_.functions.at(dep.value));
            if (std::find(dependencies.begin(), dependencies.end(), name) == dependencies.end()) {
                dependencies.push_back(name);
            }
        }
        std::string out = header(module(f), dependencies) + state_declaration(f);
        const auto state = f.name + "_state", eval = f.name + "_eval";
        const auto ret = result(output_type(f));
        if (lean_) {
            out += "def " + eval + "_step (n : Nat) (recur : " + state + " → " + ret +
                   ") (s : " + state + ") : " + ret + " :=\nmatch s with\n";
        } else {
            out += "val " + eval + "_def = Define `(" + eval + " 0 (s:" + state + ") : " + ret +
                   " = YgxExhausted)";
        }
        size_t mapped_bytes = 0;
        uint32_t generated_lines = 0;
        for (auto b : f.blocks) {
            std::string pattern = block_ctor(f, b);
            for (auto l : f.live.at(b)) {
                pattern += " " + local(l);
            }
            generated_lines += uint32_t(std::count(out.begin() + mapped_bytes, out.end(), '\n'));
            mapped_bytes = out.size();
            const auto line = generated_lines + 2;
            const auto& block_source = f.body.blocks[b];
            for (uint32_t i = 0; i < block_source.instructions.size(); ++i) {
                report_.source_map.push_back(
                    {f.name, b, i, block_source.instructions[i].span, line});
            }
            report_.source_map.push_back({f.name, b, uint32_t(block_source.instructions.size()),
                                          block_source.terminator.span, line});
            if (lean_) {
                out += "| " + pattern + " =>\n  " + block(f, b) + "\n";
            } else {
                out += " /\\\n(" + eval + " (SUC n) (" + pattern + ") =\n  " + block(f, b) + ")";
            }
        }
        out += lean_ ? "\n" : "`;\n\n";
        if (lean_) {
            // A direct primitive recursor avoids Nat.brecOn's large below tables in kernel
            // reduction of concrete fuel. Equations retain a small public rewriting interface.
            out += "def " + eval + " (fuel : Nat) : " + state + " → " + ret +
                   " :=\n  Nat.rec (fun _ => " + exhausted() + ") (fun n recur => " + eval +
                   "_step n recur) fuel\n\n";
            out += "theorem " + eval + "_zero (s : " + state + ") : " + eval +
                   " 0 s = " + exhausted() + " := rfl\n\n";
            out += "theorem " + eval + "_succ (n : Nat) (s : " + state + ") : " + eval +
                   " (n+1) s = " + eval + "_step n (" + eval + " n) s := rfl\n\n";
        }
        out += function_entry(f);
        out += monotonicity(f);
        out += completion_interface(f, uint32_t(std::count(out.begin(), out.end(), '\n') + 1));
        out += footer();
        record_symbol(f, sha256_hex(out));
        add(file(module(f)), std::move(out));
    }
    void record_symbol(const Function& f, const std::string& digest) {
        ProofExportSymbol symbol{f.source_name,   f.name, digest, f.body.span, {},
                                 file(module(f)), {},     {}};
        symbol.interface_name = f.interface_name;
        for (auto b : f.loops) {
            symbol.loop_rules.push_back(loop_name(f, b) + "_eq");
        }
        for (auto d : f.dependencies) {
            symbol.dependencies.push_back(p_.functions.at(d.value).name);
        }
        report_.symbols.push_back(std::move(symbol));
    }
};
}
void emit(const Program& p, const ProofExportOptions& o, ProofExportReport& r) {
    Emitter(p, o, r).run();
}
}

namespace yugo {
ProofExportReport export_proof(Compilation& c, const ProofExportOptions& options) {
    ProofExportReport r;
    r.backend = proof::backend_name(options.backend);
    r.target = c.module.target.triple;
    r.data_layout = c.module.target.layout.identity();
    r.overflow_checked = c.module.overflow_checked;
    try {
        const auto p = proof::exec::extract(c, options);
        proof::exec::emit(p, options, r);
        if (!p.kernels.empty()) {
            proof::exec::emit_machine(c, p, options, r);
        }
        Sha256 hash;
        hash.update(r.semantics_version);
        hash.update(r.backend);
        hash.update(r.target);
        hash.update(r.data_layout);
        hash.update(r.overflow_checked ? "checked" : "wrapping");
        for (const auto& artifact : r.artifacts) {
            hash.update(artifact.path.generic_string());
            hash.update(artifact.text);
        }
        r.digest = hex_digest(hash.finish());
    } catch (const proof::exec::Failure& e) {
        r.error = e.what();
        r.error_code = e.code;
        c.diagnostics.error(e.code, e.span, r.error);
    } catch (const std::exception& e) {
        r.error = e.what();
        r.error_code = "E0901";
        c.diagnostics.error(r.error_code, {}, "malformed executable proof export: " + r.error);
    }
    if (!r.ok()) {
        r.artifacts.clear();
        r.symbols.clear();
        r.source_map.clear();
    }
    return r;
}
std::string proof_export_json(const ProofExportReport& r, const Sources& sources) {
    auto location = [&](SourceSpan span) {
        auto value = json::Value::object();
        if (!span.file || span.file.value > sources.size()) {
            return value;
        }
        auto begin = sources.position(span);
        auto end = sources.position({span.file, span.end, span.end});
        value.set("file", sources.output_name(span.file));
        value.set("begin", span.begin);
        value.set("end", span.end);
        value.set("line", begin.line);
        value.set("column", begin.column);
        value.set("endLine", end.line);
        value.set("endColumn", end.column);
        return value;
    };
    auto root = json::Value::object();
    root.set("schema", r.schema_version);
    root.set("semantics", r.semantics_version);
    root.set("backend", r.backend);
    root.set("target", r.target);
    root.set("dataLayout", r.data_layout);
    root.set("overflowChecked", r.overflow_checked);
    root.set("generated", r.ok());
    root.set("checked", false);
    root.set("digest", r.digest);
    root.set("error", r.error);
    root.set("errorCode", r.error_code);
    auto symbols = json::Value::array();
    for (const auto& s : r.symbols) {
        auto item = json::Value::object();
        auto deps = json::Value::array();
        for (const auto& d : s.dependencies) {
            deps.push(d);
        }
        item.set("source", s.source_name);
        item.set("location", location(s.span));
        item.set("artifact", s.artifact.generic_string());
        item.set("name", s.name);
        item.set("interface", s.interface_name);
        auto rules = json::Value::array();
        for (const auto& rule : s.loop_rules) {
            rules.push(rule);
        }
        item.set("loopRules", std::move(rules));
        item.set("digest", s.digest);
        item.set("dependencies", std::move(deps));
        symbols.push(std::move(item));
    }
    root.set("symbols", std::move(symbols));
    auto artifacts = json::Value::array();
    for (const auto& a : r.artifacts) {
        auto entry = json::Value::object();
        entry.set("path", a.path.generic_string());
        entry.set("digest", sha256_hex(a.text));
        entry.set("bytes", a.text.size());
        artifacts.push(std::move(entry));
    }
    root.set("artifacts", std::move(artifacts));
    auto mappings = json::Value::array();
    for (const auto& mapping : r.source_map) {
        auto item = json::Value::object();
        item.set("symbol", mapping.symbol);
        item.set("block", mapping.block);
        item.set("instruction", mapping.instruction);
        item.set("generatedLine", mapping.generated_line);
        item.set("location", location(mapping.source));
        mappings.push(std::move(item));
    }
    root.set("sourceMap", std::move(mappings));
    return root.dump();
}
}
