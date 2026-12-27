#include "../integer_literal.h"
#include "collect.h"
#include "column_view.h"
#include "yugo/cfg/scalar_evaluation.h"
#include "yugo/frontend.h"
#include "yugo/models.h"
#include <algorithm>
#include <charconv>
#include <filesystem>
#include <functional>
#include <set>

namespace yugo::proof {
namespace {
struct InvalidSpecification {};
class Collector {
    Compilation& c_;
    Program& p_;
    FunctionId function_;
    std::vector<std::map<std::string, ExprId>> scopes_;
    std::set<uint32_t> span_parameters_;
    bool span_parameter_ = false;
    std::vector<std::vector<ExprId>> triggers_;
    bool marking_ = false;
    std::map<uint32_t, NodeId> fuel_attributes_;
    std::map<std::string, sem::TypeId> type_parameters_;
    struct GenericCall {
        uint32_t caller = 0, callee = 0;
        std::vector<sem::TypeId> arguments;
        NodeId site;
    };
    std::vector<GenericCall> generic_calls_;
    bool postcondition_ = false, logical_body_ = false;
    unsigned depth_ = 0;
    std::set<uint32_t> checked_ghost_;
    std::vector<SourceSpan> deferred_regions_;
    std::map<uint32_t, NodeId> contract_sources_;
    std::map<std::string, TypeId> model_types_;
    std::string model_scope_;
    std::set<std::string> model_executables_;
    std::set<uint32_t> generated_models_;
    std::set<uint32_t> bound_model_executables_;
    struct Depth {
        Collector& self;
        explicit Depth(Collector& self, NodeId id) : self(self) {
            if (self.depth_ >= 256) {
                self.fail(id, "logical expression nesting exceeds 256");
            }
            ++self.depth_;
        }
        ~Depth() {
            --self.depth_;
        }
    };
    const Node& node(NodeId id) const {
        return c_.ast[id];
    }
    std::string name(Atom atom) const {
        return std::string(c_.atoms.get(atom));
    }
    Function& function() {
        return p_.functions[function_.value];
    }
    [[noreturn]] void fail(NodeId id, std::string message) {
        c_.diagnostics.error("E0400", node(id).span, std::move(message));
        throw InvalidSpecification{};
    }
    // A label other than `truncating:` on a conversion, as executable code reports it (E0291):
    // ignoring it would change what the specification means.
    [[noreturn]] void conversion_label(NodeId argument, NodeId value, const std::string& target) {
        auto label = name(node(argument).name);
        auto removal = node(argument).span;
        removal.end = node(value).span.begin;
        c_.diagnostics.emit(
            {Severity::Error,
             "E0291",
             "a scalar conversion takes no '" + label + ":' label",
             node(argument).span,
             {},
             {target == "MathInt"
                  ? "'MathInt(x)' is the exact value, which always fits"
                  : "'" + target + "(x)' converts the value and must fit; '" + target +
                        "(truncating: x)' keeps the low bits of an integer"},
             {{removal, "", false}}});
        throw InvalidSpecification{};
    }
    std::string module(NodeId id) const {
        return c_.source_modules[c_.file_scopes.at(node(id).span.file.value).module.value].name;
    }
    std::string qualified(std::string spelling, NodeId where) const {
        auto dot = spelling.find('.');
        if (dot == std::string::npos) {
            if (!model_scope_.empty() && p_.names.contains(model_scope_ + "." + spelling)) {
                return model_scope_ + "." + spelling;
            }
            return module(where) + "." + spelling;
        }
        auto prefix = spelling.substr(0, dot);
        for (auto imported : c_.file_scopes.at(node(where).span.file.value).imports) {
            if (name(imported.qualifier) == prefix) {
                return c_.source_modules[imported.target.value].name + spelling.substr(dot);
            }
        }
        if (c_.models && c_.models->names.contains(module(where) + "." + prefix)) {
            return module(where) + "." + spelling;
        }
        return spelling;
    }
    std::string spelling(NodeId id) const {
        if (node(id).kind == NodeKind::Name || node(id).kind == NodeKind::Type) {
            return name(node(id).name);
        }
        if (node(id).kind == NodeKind::Member && node(id).base()) {
            return spelling(node(id).base()) + "." + name(node(id).name);
        }
        return {};
    }
    std::optional<ExprId> constant(NodeId id) {
        const auto text = spelling(id);
        if (text.empty()) {
            return std::nullopt;
        }
        const auto& declarations = c_.metaprogramming.declarations;
        auto found = declarations.find(qualified(text, id));
        if (found == declarations.end()) {
            found = declarations.find(module(id) + "." + text);
        }
        if (found == declarations.end()) {
            return std::nullopt;
        }
        const auto& declaration = found->second;
        visible(declaration.syntax, id);
        if (declaration.status != meta::Declaration::Status::Complete ||
            !c_.metaprogramming.valid(declaration.value)) {
            fail(id, "constant '" + text + "' has no evaluated value");
        }
        const auto& value = c_.metaprogramming[declaration.value];
        const auto& types = c_.semantics.types;
        Expression result;
        result.span = node(id).span;
        if (value.type == sem::builtin(mir::Builtin::Bool)) {
            result.kind = ExprKind::Boolean;
            result.type = bool_type;
            result.literal = value.integer ? "true" : "false";
            return add(std::move(result));
        }
        if (!types.integer(value.type)) {
            fail(id,
                 "only Bool and integer constants are specification values; '" + text + "' is not");
        }
        const auto numeric = types.numeric(value.type);
        const auto number =
            numeric.is_signed ? cfg::scalar_signed_value(value.integer, numeric.bits) : 0;
        result.kind = ExprKind::Integer;
        result.type = native(value.type);
        // The magnitude of a negative value; -(number + 1) cannot overflow.
        result.literal = !numeric.is_signed ? std::to_string(value.integer)
                         : number < 0 ? std::to_string(static_cast<uint64_t>(-(number + 1)) + 1)
                                      : std::to_string(number);
        if (!numeric.is_signed || number >= 0) {
            return add(std::move(result));
        }
        Expression negation;
        negation.span = result.span;
        negation.kind = ExprKind::Unary;
        negation.op = TokenKind::Minus;
        negation.type = result.type;
        negation.arguments = {add(std::move(result))};
        return add(std::move(negation));
    }
    bool ordered(TypeId type) {
        auto native = native_type(type);
        if (!native || c_.semantics.types[native].kind != sem::TypeKind::Parameter) {
            return false;
        }
        const auto& parameter = c_.semantics.types.parameter(
            std::get<sem::ParameterId>(c_.semantics.types[native].data));
        return std::any_of(parameter.protocols.begin(), parameter.protocols.end(), [&](auto id) {
            const auto& name = c_.semantics.protocols[id.value].name;
            return name == "core.Numeric" || name == "core.Integer" ||
                   name == "core.SignedInteger" || name == "core.UnsignedInteger" ||
                   name == "core.Floating";
        });
    }
    std::optional<uint64_t> constant_count(NodeId id) {
        const auto kind = node(id).kind;
        if (kind != NodeKind::Name && kind != NodeKind::Type && kind != NodeKind::Member) {
            return std::nullopt;
        }
        auto value = constant(id);
        if (!value) {
            return std::nullopt;
        }
        const auto& literal = p_.expressions[value->value];
        uint64_t count = 0;
        auto parsed = literal.kind == ExprKind::Integer
                          ? std::from_chars(literal.literal.data(),
                                            literal.literal.data() + literal.literal.size(), count)
                          : std::from_chars_result{nullptr, std::errc::invalid_argument};
        if (parsed.ec != std::errc{} || count > INT64_MAX) {
            fail(id, "a logical array size must be a nonnegative Int constant");
        }
        return count;
    }
    void visible(NodeId declaration, NodeId where) {
        if (!declaration) {
            return;
        }
        if ((node(declaration).modifiers & Private) &&
            node(declaration).span.file != node(where).span.file) {
            fail(where, "this logical declaration is private to another file");
        }
        auto from = c_.file_scopes.at(node(declaration).span.file.value).module;
        auto to = c_.file_scopes.at(node(where).span.file.value).module;
        if (!(node(declaration).modifiers & Public) && from != to &&
            !((node(declaration).modifiers & Package) && same_package(c_, from, to))) {
            fail(where, node(declaration).modifiers & Package
                            ? "this declaration is visible only within another package"
                            : "this declaration is internal to another module");
        }
    }
    TypeId native(sem::TypeId type) {
        if (!type) {
            return {};
        }
        if (type == sem::builtin(mir::Builtin::Void)) {
            return void_type;
        }
        if (type == sem::builtin(mir::Builtin::Bool)) {
            return bool_type;
        }
        if (type == sem::builtin(mir::Builtin::String) ||
            type == sem::builtin(mir::Builtin::Bytes)) {
            // Static strings and byte strings are immutable byte sequences in the logic.
            return p_.type({TypeKind::Sequence, {}, native(sem::builtin(mir::Builtin::U8))});
        }
        return p_.type({TypeKind::Native, type, {}});
    }
    sem::TypeId native_type(TypeId type) const {
        if (type == bool_type) {
            return sem::builtin(mir::Builtin::Bool);
        }
        if (type == void_type) {
            return sem::builtin(mir::Builtin::Void);
        }
        return p_.types.at(type.value).native;
    }
    bool integer(TypeId type) const {
        if (type == math_type) {
            return true;
        }
        auto t = native_type(type);
        return t && c_.semantics.types.integer(t);
    }
    bool character(TypeId type) const {
        auto t = native_type(type);
        return t && c_.semantics.types[t].kind == sem::TypeKind::Char;
    }
    ExprId snapshotted(ExprId value, NodeId where) {
        auto type = p_.expressions[value.value].type;
        if (p_.types[type.value].kind == TypeKind::Sequence) {
            return value;
        }
        Expression result;
        result.span = node(where).span;
        result.kind = ExprKind::Snapshot;
        result.type = p_.type({TypeKind::Sequence, {}, element(type, where)});
        result.arguments = {value};
        return add(std::move(result));
    }
    sem::TypeId local_vector_element(sem::TypeId type) const {
        const auto& types = c_.semantics.types;
        if (type && types[type].kind == sem::TypeKind::Record) {
            const auto& record = types[type];
            if (record.definition && types[record.definition].name == "core.LocalVector" &&
                record.arguments.size() == 1) {
                return record.arguments.front().type;
            }
        }
        return {};
    }
    TypeId element(TypeId type, NodeId where) {
        const auto& logical = p_.types.at(type.value);
        if (logical.kind == TypeKind::Sequence) {
            return logical.element;
        }
        auto t = logical.native;
        if (t) {
            auto& types = c_.semantics.types;
            if (types[t].kind == sem::TypeKind::Array) {
                return native(types.array(t).element);
            }
            if (types[t].kind == sem::TypeKind::Span) {
                return native(types.span(t).element);
            }
            if (storage(t)) {
                return native(types.owner(t).element);
            }
            if (auto row = detail::growable_column_element(types, t)) {
                return native(row);
            }
            if (auto element = local_vector_element(t)) {
                return native(element);
            }
        }
        fail(where, "expected an array, span, Storage, Columns, LocalVector or logical Seq");
    }
    bool storage(sem::TypeId type) const {
        return type && c_.semantics.types[type].kind == sem::TypeKind::Owner &&
               c_.semantics.types.owner(type).kind == cfg::OwnerKind::Storage;
    }
    std::optional<uint32_t> callable_predicate(NodeId callee) const {
        if (node(callee).kind != NodeKind::Member || !node(callee).base() ||
            !value_receiver(node(callee).base())) {
            return std::nullopt;
        }
        auto spelling = name(node(callee).name);
        return spelling == "requires"  ? std::optional<uint32_t>(0)
               : spelling == "ensures" ? std::optional<uint32_t>(1)
                                       : std::nullopt;
    }
    ExprId callable_expression(NodeId id, uint32_t predicate, std::span<const NodeId> arguments,
                               Expression result) {
        auto& types = c_.semantics.types;
        auto base = expression(node(node(id).callee()).base());
        auto shape = callable(types, native_type(p_.expressions[base.value].type));
        const auto* spelling = predicate ? "ensures" : "requires";
        if (!shape) {
            callable_error(id, std::string("'") + spelling +
                                   "' applies to a callable: a Call or CallMut bound, a closure "
                                   "or a function pointer");
        }
        if (shape->mode == cfg::CallMode::Consuming) {
            callable_error(id, "CallOnce callables have no contracts yet");
        }
        const auto signature = types.function(shape->signature);
        if (signature.evidence || signature.borrows_environment || types.scoped(signature.result)) {
            callable_error(id, "callables with effects or view results have no contracts yet");
        }
        auto count = signature.parameters.size() - signature.evidence + predicate;
        if (arguments.size() != count) {
            callable_error(id, std::string("'") + spelling + "' takes " + std::to_string(count) +
                                   (predicate ? " arguments: the call's and its result"
                                              : " arguments, the call's"));
        }
        result.kind = ExprKind::Callable;
        result.index = predicate;
        result.type = bool_type;
        result.arguments.push_back(base);
        for (size_t i = 0; i < arguments.size(); ++i) {
            if (node(arguments[i]).name) {
                fail(arguments[i], "callable contract arguments are positional");
            }
            bool returned = predicate && i + 1 == arguments.size();
            if (!returned && signature.convention(i) == cfg::Convention::Inout) {
                callable_error(arguments[i], "inout parameters of callables have no contracts yet");
            }
            auto type = native(returned ? signature.result : signature.parameters[i]);
            auto value = expression(node(arguments[i]).operand(), type);
            expect(value, type, arguments[i]);
            result.arguments.push_back(value);
        }
        return add(std::move(result));
    }
    std::optional<SequenceOperation> sequence_operation(NodeId callee) const {
        if (node(callee).kind != NodeKind::Member || !node(callee).base() ||
            !value_receiver(node(callee).base())) {
            return std::nullopt;
        }
        static const std::map<std::string, SequenceOperation> operations{
            {"appending", SequenceOperation::Appending},
            {"updating", SequenceOperation::Updating},
            {"dropping_last", SequenceOperation::DroppingLast},
            {"dropping_first", SequenceOperation::DroppingFirst},
            {"subrange", SequenceOperation::Subrange}};
        auto found = operations.find(name(node(callee).name));
        return found == operations.end() ? std::nullopt : std::optional(found->second);
    }
    bool value_receiver(NodeId id) const {
        while (node(id).kind == NodeKind::Member && node(id).base()) {
            id = node(id).base();
        }
        if (node(id).kind != NodeKind::Name) {
            return true;
        }
        auto text = name(node(id).name);
        return (text == "result" && postcondition_) || lookup(text);
    }
    struct Annotation {
        TypeId logical;
        // StaticString and StaticBytes share a logical type but have distinct storage types.
        sem::TypeId stored;
    };
    Annotation native_annotation(sem::TypeId type) {
        return {native(type), type};
    }
    TypeId annotation(NodeId id) {
        return resolve_annotation(id).logical;
    }
    Annotation resolve_annotation(NodeId id, bool optional = true) {
        if (!id) {
            return native_annotation(sem::builtin(mir::Builtin::Void));
        }
        Depth depth(*this, id);
        auto syntax = node(id);
        if (syntax.kind == NodeKind::OpaqueResult) {
            c_.diagnostics.error("E0310", syntax.span,
                                 "logical signatures cannot introduce opaque results");
            throw InvalidSpecification{};
        }
        if ((syntax.marks & Optional) && optional) {
            auto inner = resolve_annotation(id, false);
            if (inner.logical == void_type) {
                fail(id, "Optional requires a native value type");
            }
            if (inner.stored) {
                return native_annotation(c_.semantics.types.optional(inner.stored));
            }
            return {model_outcome_type("Optional", {inner.logical}), {}};
        }
        if (syntax.marks & Grouped) {
            return resolve_annotation(syntax.grouped_type());
        }
        auto text = name(syntax.name);
        auto args = c_.ast.children(id);
        if (c_.models) {
            if (auto type = model_named_type(text, id, args)) {
                return {type, native_type(type)};
            }
        }
        if (auto found = type_parameters_.find(text);
            found != type_parameters_.end() && args.empty()) {
            return native_annotation(found->second);
        }
        if (text == "MathInt" && args.empty()) {
            return {math_type, {}};
        }
        if (text == "Seq" && args.size() == 1) {
            return {p_.type({TypeKind::Sequence, {}, annotation(args.front())}), {}};
        }
        if (text == "ReadSpan" && args.size() == 1) {
            if (!span_parameter_) {
                fail(id, "ReadSpan<T> is a logical parameter type only (read as Seq<T>); use "
                         "Seq<T> here");
            }
            return {p_.type({TypeKind::Sequence, {}, annotation(args.front())}), {}};
        }
        if (text == "WriteSpan") {
            fail(id, "logical functions read values; a WriteSpan has no logical meaning");
        }
        // Either family's handle is its read-only payload.
        const bool atomic = text == "AtomicShared" || text == "sync.Shared";
        if ((text == "Shared" || atomic) && args.size() == 1) {
            auto element = resolve_annotation(args.front()).stored;
            if (!element || element == sem::builtin(mir::Builtin::Void)) {
                fail(args.front(), "a logical Shared handle requires a native value payload");
            }
            return native_annotation(c_.semantics.types.owner(
                atomic ? sem::OwnerKind::AtomicShared : sem::OwnerKind::Shared, element));
        }
        if (text == "Optional" && args.size() == 1) {
            auto payload = resolve_annotation(args.front());
            if (payload.logical == void_type) {
                fail(args.front(), "logical outcomes require value payloads");
            }
            if (payload.stored) {
                return native_annotation(c_.semantics.types.optional(payload.stored));
            }
            return {model_outcome_type(text, {payload.logical}), {}};
        }
        if (text == "Result" && args.size() == 2) {
            auto value = resolve_annotation(args[0]);
            if (value.logical == void_type) {
                fail(args[0], "logical outcomes require value payloads");
            }
            auto error = resolve_annotation(args[1]);
            if (error.logical == void_type) {
                fail(args[1], "logical outcomes require value payloads");
            }
            if (value.stored && error.stored) {
                return native_annotation(c_.semantics.types.result(value.stored, error.stored));
            }
            return {model_outcome_type(text, {value.logical, error.logical}), {}};
        }
        if (text == "Tuple" || text == "Optional" || text == "Result" || text == "FixedArray") {
            std::vector<sem::TypeId> elements;
            for (auto arg : args) {
                auto value = resolve_annotation(arg).stored;
                if (!value || value == sem::builtin(mir::Builtin::Void)) {
                    fail(arg, "stored logical aggregates require native value elements");
                }
                elements.push_back(value);
            }
            if (text == "Tuple") {
                return native_annotation(c_.semantics.types.tuple(elements));
            }
            if (text == "FixedArray" && elements.size() == 1 && syntax.extent() &&
                node(syntax.extent()).kind == NodeKind::Integer) {
                auto text = integer_text(syntax.extent());
                uint64_t count = 0;
                auto parsed = std::from_chars(text.data(), text.data() + text.size(), count);
                if (parsed.ec != std::errc{} || count > INT64_MAX) {
                    fail(id, "logical array extent is too large");
                }
                return native_annotation(c_.semantics.types.array(elements[0], count));
            }
            if (text == "FixedArray" && elements.size() == 1 && syntax.extent()) {
                if (auto count = constant_count(syntax.extent())) {
                    return native_annotation(c_.semantics.types.array(elements[0], *count));
                }
            }
            fail(id, "invalid logical aggregate annotation");
        }
        auto t = c_.semantics.types.named(text);
        if (!t) {
            t = c_.semantics.types.named(qualified(text, id));
        }
        if (t && args.empty() && c_.semantics.types[t].parameters.empty()) {
            visible(c_.semantics.types[t].declaration, id);
            return native_annotation(t);
        }
        if (t && !args.empty() && args.size() == c_.semantics.types[t].parameters.size()) {
            visible(c_.semantics.types[t].declaration, id);
            return native_annotation(application(t, args));
        }
        fail(id, "unknown logical type; use MathInt, Seq<T>, or a declared value type");
    }
    sem::TypeId application(sem::TypeId definition, std::span<const NodeId> args) {
        auto& types = c_.semantics.types;
        const auto parameters = types[definition].parameters;
        if (!types[definition].constraints.empty()) {
            generic_error(args.front(), "generic types with where clauses are not supported in "
                                        "logical annotations yet");
        }
        std::vector<sem::Argument> arguments;
        for (size_t i = 0; i < args.size(); ++i) {
            const auto generic = types.parameter(parameters[i]);
            if (generic.size) {
                generic_error(args[i], "size arguments are not supported in logical annotations");
            }
            auto value = resolve_annotation(args[i]).stored;
            if (!value || value == sem::builtin(mir::Builtin::Void)) {
                generic_error(args[i], "type arguments are native value types; MathInt and Seq "
                                       "are logical only");
            }
            bool admitted = !generic.unsized && !generic.callable && !generic.const_value &&
                            !generic.atomic_value && !generic.integer_bits &&
                            !generic.floating_bits && !generic.zero_valid &&
                            !generic.any_bits_valid && !generic.evidence &&
                            (!generic.copyable || types.copyable(value)) &&
                            (!generic.bitwise_copyable || types.bitwise_copyable(value)) &&
                            (!generic.send || types.sendable(value)) &&
                            (!generic.sync || types.shareable(value));
            for (auto protocol : generic.protocols) {
                admitted = admitted && types.conforms(value, protocol);
            }
            if (!admitted) {
                generic_error(args[i], "'" + types[value].name + "' does not meet the bounds of '" +
                                           generic.display_name + "' in '" +
                                           types[definition].name + "'");
            }
            arguments.push_back({value, {}});
        }
        return types.apply(definition, std::move(arguments));
    }
    ExprId add(Expression expression) {
        if (p_.expressions.size() >= 1000000) {
            throw std::length_error("logical expression budget exceeded");
        }
        ExprId result{static_cast<uint32_t>(p_.expressions.size())};
        p_.expressions.push_back(std::move(expression));
        return result;
    }
    StmtId add(Statement statement) {
        if (p_.statements.size() >= 1000000) {
            throw std::length_error("logical statement budget exceeded");
        }
        StmtId result{static_cast<uint32_t>(p_.statements.size())};
        p_.statements.push_back(std::move(statement));
        return result;
    }
    VariableId variable(std::string spelling, TypeId type, SourceSpan span, bool mut = false) {
        VariableId result{static_cast<uint32_t>(p_.variables.size())};
        p_.variables.push_back({std::move(spelling), type, span, mut});
        return result;
    }
    void bind(std::string spelling, ExprId value, NodeId where) {
        if (scopes_.back().contains(spelling)) {
            fail(where, "duplicate logical binding");
        }
        scopes_.back().emplace(std::move(spelling), value);
    }
    ExprId lookup(std::string spelling) const {
        for (auto scope = scopes_.rbegin(); scope != scopes_.rend(); ++scope) {
            if (auto found = scope->find(spelling); found != scope->end()) {
                return found->second;
            }
        }
        return {};
    }
    void expect(ExprId value, TypeId type, NodeId where) {
        if (p_.expressions[value.value].type != type) {
            if (asm_loop_ && integer(type) && integer(p_.expressions[value.value].type)) {
                fail(where, "logical types differ; use MathInt(...) on both sides when comparing "
                            "an asm register with a machine integer");
            }
            fail(where, "logical types differ; use an explicit numeric conversion");
        }
    }
    std::string integer_text(NodeId id) {
        auto text = c_.sources.text(node(id).span);
        const auto radix = detail::integer_radix(text);
        if (text.size() > 8192 || text.size() - std::count(text.begin(), text.end(), '_') > 4096 ||
            radix.prefix == text.size()) {
            fail(id, "logical integer is too large");
        }
        std::string decimal = "0";
        for (size_t i = radix.prefix; i < text.size(); ++i) {
            if (text[i] == '_') {
                continue;
            }
            unsigned digit = detail::integer_digit(text[i]);
            if (digit >= radix.base) {
                fail(id, "invalid logical integer literal");
            }
            unsigned carry = digit;
            for (auto it = decimal.rbegin(); it != decimal.rend(); ++it) {
                carry += unsigned(*it - '0') * radix.base;
                *it = char('0' + carry % 10);
                carry /= 10;
            }
            while (carry) {
                decimal.insert(decimal.begin(), char('0' + carry % 10));
                carry /= 10;
            }
        }
        return decimal;
    }
    ExprId native_record(NodeId id, sem::TypeId record) {
        const auto& type = c_.semantics.types[record];
        const auto declaration = type.declaration;
        visible(declaration, id);
        if (!type.definition && !type.parameters.empty()) {
            fail(id, "generic structs cannot be constructed in specifications yet");
        }
        const auto& layout = c_.semantics.types.record(record);
        if (layout.repr_c || layout.union_layout) {
            fail(id, "C-layout structs and unions cannot be constructed in specifications");
        }
        for (auto member : c_.ast.children(declaration)) {
            if (node(member).kind == NodeKind::Contract) {
                fail(id, "a struct with a type invariant is constructed only by its own code");
            }
            if (node(member).kind == NodeKind::Field && (node(member).modifiers & Private) &&
                node(member).span.file != node(id).span.file) {
                fail(id, "this struct has fields private to another file");
            }
        }
        auto arguments = c_.ast.children(id);
        if (arguments.size() != layout.fields.size()) {
            fail(id, "a specification constructs a struct with every field, in declaration order");
        }
        Expression result;
        result.span = node(id).span;
        result.kind = ExprKind::Construct;
        result.type = native(record);
        for (size_t i = 0; i < arguments.size(); ++i) {
            if (name(node(arguments[i]).name) != layout.fields[i].name) {
                fail(arguments[i], "expected field '" + layout.fields[i].name + "' here");
            }
            auto field = native(layout.fields[i].type);
            auto value = expression(node(arguments[i]).operand(), field);
            expect(value, field, arguments[i]);
            result.arguments.push_back(value);
        }
        return add(std::move(result));
    }
    ExprId expression(NodeId id, TypeId expected = {}, bool proof_call = false) {
        Depth depth(*this, id);
        auto syntax = node(id);
        Expression result;
        result.span = syntax.span;
        if (c_.models && syntax.kind == NodeKind::Call) {
            auto text = spelling(syntax.callee());
            if (auto type = model_named_type(text, syntax.callee(), {})) {
                const auto fields = p_.records.at(p_.types[type.value].aggregate).fields;
                auto arguments = c_.ast.children(id);
                if (arguments.size() != fields.size()) {
                    model_error(id, "logical record construction requires every field");
                }
                result.kind = ExprKind::Construct;
                result.type = type;
                result.arguments.resize(fields.size());
                for (auto argument : arguments) {
                    auto field_name = name(node(argument).name);
                    auto found = std::find_if(fields.begin(), fields.end(), [&](const auto& field) {
                        return field.name == field_name;
                    });
                    if (found == fields.end() || result.arguments[found - fields.begin()]) {
                        model_error(argument, "name each logical record field exactly once");
                    }
                    auto value = expression(node(argument).operand(), found->type);
                    expect(value, found->type, argument);
                    result.arguments[found - fields.begin()] = value;
                }
                return add(std::move(result));
            }
        }
        auto member = syntax.kind == NodeKind::Call ? syntax.callee() : id;
        if (expected && p_.types[expected.value].kind == TypeKind::Enum &&
            (syntax.kind == NodeKind::Nil || node(member).kind == NodeKind::Member)) {
            const auto variants = p_.enumerations[p_.types[expected.value].aggregate].variants;
            auto tag = syntax.kind == NodeKind::Nil ? "none" : name(node(member).name);
            auto found = std::find_if(variants.begin(), variants.end(),
                                      [&](const auto& variant) { return variant.name == tag; });
            if (found == variants.end() ||
                (node(member).kind == NodeKind::Member && node(member).base())) {
                fail(id, "use an unqualified logical outcome case");
            }
            auto arguments =
                syntax.kind == NodeKind::Call ? c_.ast.children(id) : std::span<const NodeId>{};
            const auto fields = p_.records[p_.types[found->payload.value].aggregate].fields;
            if (arguments.size() != fields.size()) {
                fail(id, "logical outcome payload count does not match");
            }
            result.kind = ExprKind::Variant;
            result.type = expected;
            result.index = static_cast<uint32_t>(found - variants.begin());
            for (size_t i = 0; i < fields.size(); ++i) {
                auto value = expression(node(arguments[i]).operand(), fields[i].type);
                expect(value, fields[i].type, arguments[i]);
                result.arguments.push_back(value);
            }
            return add(std::move(result));
        }
        if (syntax.kind == NodeKind::Nil || node(member).kind == NodeKind::Member) {
            auto t = expected ? native_type(expected) : sem::TypeId{};
            if (node(member).kind == NodeKind::Member && node(member).base()) {
                auto spelling = this->spelling(node(member).base());
                auto named = c_.semantics.types.named(qualified(spelling, id));
                if (!named) {
                    named = c_.semantics.types.named(spelling);
                }
                t = named;
            }
            if (t && c_.semantics.types[t].kind == sem::TypeKind::Enum) {
                auto variant_name =
                    syntax.kind == NodeKind::Nil ? std::string("none") : name(node(member).name);
                const auto& variants = c_.semantics.types.enumeration(t).variants;
                auto variant =
                    std::find_if(variants.begin(), variants.end(),
                                 [&](const auto& value) { return value.name == variant_name; });
                if (variant == variants.end()) {
                    fail(id, "unknown logical enum case");
                }
                visible(c_.semantics.types[t].declaration, id);
                auto fields = c_.semantics.types.record(variant->payload).fields;
                auto arguments =
                    syntax.kind == NodeKind::Call ? c_.ast.children(id) : std::span<const NodeId>{};
                if (arguments.size() != fields.size()) {
                    fail(id, "enum case payload count does not match");
                }
                for (size_t i = 0; i < arguments.size(); ++i) {
                    if (node(arguments[i]).name) {
                        fail(arguments[i], "enum payload arguments are positional");
                    }
                    auto value = expression(node(arguments[i]).operand(), native(fields[i].type));
                    expect(value, native(fields[i].type), arguments[i]);
                    result.arguments.push_back(value);
                }
                result.kind = ExprKind::Variant;
                result.type = native(t);
                result.index = static_cast<uint32_t>(variant - variants.begin());
                return add(std::move(result));
            }
        }
        switch (syntax.kind) {
        case NodeKind::Tuple:
            if (!c_.ast.children(id).empty()) {
                fail(id, "only the empty tuple can be constructed in specifications");
            }
            result.kind = ExprKind::Construct;
            result.type = native(c_.semantics.types.tuple({}));
            return add(std::move(result));
        case NodeKind::Integer:
            result.kind = ExprKind::Integer;
            result.type = expected && integer(expected) ? expected : math_type;
            result.literal = integer_text(id);
            return add(std::move(result));
        case NodeKind::Byte:
            result.kind = ExprKind::Integer;
            result.type = native(sem::builtin(mir::Builtin::U8));
            result.literal =
                std::to_string(static_cast<unsigned char>(c_.atoms.get(syntax.name).front()));
            return add(std::move(result));
        case NodeKind::Character:
            result.kind = ExprKind::Integer;
            result.type = native(sem::builtin(mir::Builtin::Char));
            result.literal =
                std::to_string(decode_utf8_scalar(c_.atoms.get(syntax.name)).value_or(0));
            return add(std::move(result));
        case NodeKind::Boolean:
            result.kind = ExprKind::Boolean;
            result.type = bool_type;
            result.literal = syntax.op == TokenKind::True ? "true" : "false";
            return add(std::move(result));
        case NodeKind::String:
        case NodeKind::Bytes:
            // Static strings and byte strings are byte sequences in the logic.
            result.kind = ExprKind::Bytes;
            result.type = native(sem::builtin(mir::Builtin::Bytes));
            result.literal = c_.atoms.get(syntax.name);
            return add(std::move(result));
        case NodeKind::Name: {
            auto text = name(syntax.name);
            if (text == "result" && postcondition_) {
                if (function().result == void_type) {
                    fail(id, "Void has no result value");
                }
                result.kind = ExprKind::Result;
                result.type = function().result;
                return add(std::move(result));
            }
            bool reg = asm_registers_ && std::ranges::any_of(*asm_registers_, [&](const auto& r) {
                           return r.name == text;
                       });
            if (!reg) {
                if (auto binding = lookup(text)) {
                    auto copy = p_.expressions[binding.value];
                    copy.span = syntax.span;
                    return add(std::move(copy));
                }
                if (auto value = constant(id)) {
                    return *value;
                }
            }
            if (asm_loop_) {
                // In a clause at an asm label, a name that is nothing else is a register of
                // the block: an integer variable the proof binds at the label.
                auto found = std::find_if(asm_loop_->registers.begin(), asm_loop_->registers.end(),
                                          [&](const auto& entry) { return entry.first == text; });
                if (found == asm_loop_->registers.end()) {
                    asm_loop_->registers.push_back({text, variable(text, math_type, syntax.span)});
                    found = std::prev(asm_loop_->registers.end());
                }
                result.kind = ExprKind::Variable;
                result.type = math_type;
                result.variable = found->second;
                return add(std::move(result));
            }
            fail(id, "unknown specification binding '" + text + "'");
        }
        case NodeKind::SwitchExpression:
            return switch_value(id, expected);
        case NodeKind::IfExpression: {
            if (!syntax.else_body()) {
                fail(id, "a specification 'if' value needs an 'else' branch");
            }
            const bool listed = node(syntax.condition()).kind == NodeKind::ConditionList;
            auto branch = [&](NodeId body, TypeId wanted) {
                if (node(body).kind == NodeKind::IfExpression) {
                    return expression(body, wanted);
                }
                return expression(branch_value(body, "if"), wanted);
            };
            ExprId condition, yes;
            auto first = [&](TypeId wanted) {
                if (listed) {
                    scopes_.emplace_back();
                    condition = condition_list(syntax.condition());
                } else {
                    condition = expression(syntax.condition(), bool_type);
                    expect(condition, bool_type, id);
                }
                yes = branch(syntax.body(), wanted);
                if (listed) {
                    scopes_.pop_back();
                }
            };
            first(expected);
            auto no = branch(syntax.else_body(), p_.expressions[yes.value].type);
            if (p_.expressions[yes.value].type != p_.expressions[no.value].type &&
                p_.expressions[yes.value].kind == ExprKind::Integer) {
                first(p_.expressions[no.value].type);
            }
            const auto type = p_.expressions[yes.value].type;
            expect(no, type, id);
            result.kind = ExprKind::Conditional;
            result.type = type;
            result.arguments = {condition, yes, no};
            return add(std::move(result));
        }
        case NodeKind::Unary:
            if (syntax.op != TokenKind::Minus && syntax.op != TokenKind::Plus &&
                syntax.op != TokenKind::Bang && syntax.op != TokenKind::Tilde) {
                fail(id, "proof expressions cannot borrow, consume or execute runtime operations");
            }
            result.kind = ExprKind::Unary;
            result.op = syntax.op;
            result.arguments = {expression(syntax.operand(), expected)};
            result.type = p_.expressions[result.arguments.front().value].type;
            if (syntax.op == TokenKind::Bang ? result.type != bool_type : !integer(result.type)) {
                fail(id, "invalid logical unary operand");
            }
            return add(std::move(result));
        case NodeKind::Binary: {
            bool boolean = syntax.op == TokenKind::AndAnd || syntax.op == TokenKind::OrOr ||
                           syntax.op == TokenKind::Implies;
            auto left = expression(syntax.lhs(), boolean ? bool_type : expected);
            auto right = expression(syntax.rhs(), p_.expressions[left.value].type);
            if ((node(syntax.lhs()).kind == NodeKind::Integer ||
                 (node(syntax.lhs()).kind == NodeKind::Unary &&
                  node(node(syntax.lhs()).operand()).kind == NodeKind::Integer)) &&
                p_.expressions[left.value].type != p_.expressions[right.value].type) {
                left = expression(syntax.lhs(), p_.expressions[right.value].type);
            }
            auto type = p_.expressions[left.value].type;
            expect(right, type, id);
            bool comparison =
                syntax.op == TokenKind::EqualEqual || syntax.op == TokenKind::BangEqual ||
                syntax.op == TokenKind::Less || syntax.op == TokenKind::LessEqual ||
                syntax.op == TokenKind::Greater || syntax.op == TokenKind::GreaterEqual;
            if (boolean
                    ? type != bool_type
                    : (syntax.op != TokenKind::EqualEqual && syntax.op != TokenKind::BangEqual &&
                       !integer(type) && !(comparison && (character(type) || ordered(type))))) {
                fail(id, "invalid logical binary operands");
            }
            result.kind = ExprKind::Binary;
            result.op = syntax.op;
            result.type = boolean || comparison ? bool_type : type;
            result.arguments = {left, right};
            return add(std::move(result));
        }
        case NodeKind::Member: {
            // Extent field operands bind hidden locals spelled like their paths. A nearer
            // binding of the root shadows the path, just as it does in executable code.
            auto path = spelling(id);
            if (auto dot = path.find('.'); dot != std::string::npos && dot != 0) {
                auto root = path.substr(0, dot);
                for (auto scope = scopes_.rbegin(); scope != scopes_.rend(); ++scope) {
                    if (auto found = scope->find(path); found != scope->end()) {
                        return found->second;
                    }
                    if (scope->contains(root)) {
                        break;
                    }
                }
            }
            if (node(syntax.base()).kind == NodeKind::Name &&
                !lookup(name(node(syntax.base()).name))) {
                if (auto value = constant(id)) {
                    return *value;
                }
            }
            auto base = expression(syntax.base());
            auto type = p_.expressions[base.value].type;
            auto native_base = native_type(type);
            if (p_.types[type.value].kind == TypeKind::Record) {
                const auto& fields = p_.records.at(p_.types[type.value].aggregate).fields;
                auto found = std::find_if(fields.begin(), fields.end(), [&](const auto& field) {
                    return field.name == name(syntax.name);
                });
                if (found == fields.end()) {
                    fail(id, "unknown model state field '" + name(syntax.name) + "'");
                }
                result.kind = ExprKind::Field;
                result.index = static_cast<uint32_t>(found - fields.begin());
                result.type = found->type;
                if (c_.models) {
                    for (const auto& model : c_.models->models) {
                        if (model.state == type) {
                            c_.models->references[id.value] =
                                model.fields[result.index].declaration;
                            break;
                        }
                    }
                }
            } else if (name(syntax.name) == "pointee" && native_base &&
                       c_.semantics.types[native_base].kind == sem::TypeKind::Reference) {
                result.kind = ExprKind::Pointee;
                result.type = native(c_.semantics.types.pointer(native_base).element);
            } else if (name(syntax.name) == "pointee" && native_base &&
                       c_.semantics.types[native_base].kind == sem::TypeKind::Owner &&
                       cfg::shared_family(c_.semantics.types.owner(native_base).kind)) {
                result.kind = ExprKind::Pointee;
                result.type = native(c_.semantics.types.owner(native_base).element);
            } else if (name(syntax.name) == "count" &&
                       (p_.types[type.value].kind == TypeKind::Sequence ||
                        (native_base &&
                         (c_.semantics.types[native_base].kind == sem::TypeKind::Array ||
                          c_.semantics.types[native_base].kind == sem::TypeKind::Span ||
                          storage(native_base) || local_vector_element(native_base) ||
                          detail::growable_column_element(c_.semantics.types, native_base))))) {
                (void)element(type, id);
                result.kind = ExprKind::Count;
                result.type = p_.types[type.value].kind == TypeKind::Sequence
                                  ? math_type
                                  : native(c_.semantics.types.named("Int"));
            } else if (name(syntax.name) == "remaining" && native_base &&
                       c_.semantics.types[native_base].kind == sem::TypeKind::Record &&
                       (c_.semantics.types[native_base].name == "core.FixedRegion" ||
                        c_.semantics.types[native_base].name == "core.Region")) {
                result.kind = ExprKind::RegionRemaining;
                result.type = native(c_.semantics.types.named("Int"));
            } else if (name(syntax.name) == "capacity" &&
                       (storage(native_base) || local_vector_element(native_base) ||
                        detail::growable_column_element(c_.semantics.types, native_base))) {
                result.kind = ExprKind::Capacity;
                result.type = native(c_.semantics.types.named("Int"));
            } else {
                auto t = native_type(type);
                if (!t || (c_.semantics.types[t].kind != sem::TypeKind::Record &&
                           c_.semantics.types[t].kind != sem::TypeKind::Tuple)) {
                    fail(id, "logical field selection requires a plain record or tuple");
                }
                const auto& fields = c_.semantics.types.record(t).fields;
                auto found = std::find_if(fields.begin(), fields.end(), [&](const auto& field) {
                    return field.name == name(syntax.name);
                });
                if (found == fields.end()) {
                    fail(id, "unknown logical field");
                }
                visible(c_.semantics.types[t].declaration, id);
                result.kind = ExprKind::Field;
                result.index = static_cast<uint32_t>(found - fields.begin());
                result.type = native(found->type);
            }
            result.arguments = {base};
            return add(std::move(result));
        }
        case NodeKind::Index: {
            auto base = expression(syntax.base());
            auto index = expression(syntax.rhs());
            auto type = p_.expressions[base.value].type;
            auto& types = c_.semantics.types;
            auto source = native_type(type);
            if (local_vector_element(source)) {
                base = snapshotted(base, syntax.base());
                type = p_.expressions[base.value].type;
            }
            if (source && types[source].kind == sem::TypeKind::Record &&
                types.record(source).columns) {
                // The checked symbolic representation of FixedColumns is an array of rows.
                Expression rows;
                rows.kind = ExprKind::Field;
                rows.type = native(types.record(source).fields[0].type);
                rows.span = node(syntax.base()).span;
                rows.arguments = {base};
                type = rows.type;
                base = add(std::move(rows));
            }
            auto index_type = p_.expressions[index.value].type;
            if (!integer(index_type)) {
                auto span = native_type(type);
                auto branded = native_type(index_type);
                if (!span || types[span].kind != sem::TypeKind::Span || !branded ||
                    !c_.semantics.index_definition ||
                    types[branded].definition != c_.semantics.index_definition ||
                    types[branded].arguments.size() != 1 || !types.span(span).brand ||
                    types.span(span).brand != types[branded].arguments[0].type) {
                    fail(id, "index must be an integer or an index of the span's extent");
                }
                Expression field;
                field.kind = ExprKind::Field;
                field.type = native(c_.semantics.types.named("Int"));
                field.span = node(syntax.rhs()).span;
                field.arguments = {index};
                index = add(std::move(field));
            }
            result.kind = ExprKind::Index;
            result.type = element(type, id);
            result.arguments = {base, index};
            return add(std::move(result));
        }
        case NodeKind::Quantifier: {
            scopes_.emplace_back();
            triggers_.emplace_back();
            std::vector<VariableId> variables;
            for (auto parameter : c_.ast.children(id)) {
                auto type = annotation(node(parameter).annotation());
                auto native_domain = native_type(type);
                if (type == void_type ||
                    (native_domain &&
                     (c_.semantics.types[native_domain].kind == sem::TypeKind::Span ||
                      c_.semantics.types[native_domain].kind == sem::TypeKind::Reference))) {
                    fail(parameter, "quantifiers range over values; quantify over indices of a "
                                    "view instead");
                }
                auto var = variable(name(node(parameter).name), type, node(parameter).span);
                variables.push_back(var);
                Expression reference;
                reference.kind = ExprKind::Variable;
                reference.type = type;
                reference.variable = var;
                reference.span = node(parameter).span;
                bind(name(node(parameter).name), add(std::move(reference)), parameter);
            }
            auto body = expression(syntax.operand(), bool_type);
            expect(body, bool_type, id);
            scopes_.pop_back();
            auto marked = std::move(triggers_.back());
            triggers_.pop_back();
            for (auto it = variables.rbegin(); it != variables.rend(); ++it) {
                Expression quantifier;
                quantifier.kind =
                    name(syntax.name) == "forall" ? ExprKind::Forall : ExprKind::Exists;
                quantifier.type = bool_type;
                quantifier.variable = *it;
                quantifier.span = syntax.span;
                quantifier.arguments = {body};
                body = add(std::move(quantifier));
            }
            if (!marked.empty()) {
                std::set<uint32_t> covered;
                for (auto term : marked) {
                    mentioned(term, covered);
                }
                for (auto variable : variables) {
                    if (!covered.contains(variable.value)) {
                        trigger_error(id, "the trigger terms must mention every quantified "
                                          "variable, including '" +
                                              p_.variables[variable.value].name + "'");
                    }
                }
                p_.triggers[body.value] = {static_cast<uint32_t>(variables.size()),
                                           std::move(marked)};
            }
            return body;
        }
        case NodeKind::Call: {
            auto callee = spelling(syntax.callee());
            auto arguments = c_.ast.children(id);
            if (auto predicate = callable_predicate(syntax.callee())) {
                return callable_expression(id, *predicate, arguments, std::move(result));
            }
            if (auto method = sequence_operation(syntax.callee())) {
                auto base = expression(node(syntax.callee()).base());
                auto type = p_.expressions[base.value].type;
                if (p_.types[type.value].kind != TypeKind::Sequence) {
                    fail(id, "'" + name(node(syntax.callee()).name) +
                                 "' applies to a Seq; take a snapshot first");
                }
                static constexpr size_t arity[] = {1, 2, 0, 0, 2};
                if (arguments.size() != arity[static_cast<uint32_t>(*method)]) {
                    fail(id, "'" + name(node(syntax.callee()).name) + "' takes " +
                                 std::to_string(arity[static_cast<uint32_t>(*method)]) +
                                 " arguments");
                }
                result.kind = ExprKind::Sequence;
                result.index = static_cast<uint32_t>(*method);
                result.type = type;
                result.arguments.push_back(base);
                const auto element_type = p_.types[type.value].element;
                for (size_t i = 0; i < arguments.size(); ++i) {
                    if (node(arguments[i]).name) {
                        fail(arguments[i], "Seq operation arguments are positional");
                    }
                    bool position = *method == SequenceOperation::Subrange ||
                                    (*method == SequenceOperation::Updating && i == 0);
                    auto value = expression(node(arguments[i]).operand(),
                                            position ? math_type : element_type);
                    if (position ? !integer(p_.expressions[value.value].type)
                                 : p_.expressions[value.value].type != element_type) {
                        fail(arguments[i], position ? "Seq positions are integers"
                                                    : "logical types differ; use an explicit "
                                                      "numeric conversion");
                    }
                    result.arguments.push_back(value);
                }
                return add(std::move(result));
            }
            if (callee == "trigger") {
                if (triggers_.empty()) {
                    trigger_error(id, "trigger(e) marks a term inside a quantifier");
                }
                if (arguments.size() != 1 || node(arguments[0]).name) {
                    trigger_error(id, "use trigger(e) with one term");
                }
                if (marking_) {
                    trigger_error(id, "trigger terms cannot contain other triggers");
                }
                marking_ = true;
                auto term = expression(node(arguments[0]).operand(), expected);
                marking_ = false;
                auto kind = p_.expressions[term.value].kind;
                if (kind != ExprKind::Call && kind != ExprKind::Index && kind != ExprKind::Field &&
                    kind != ExprKind::Callable) {
                    trigger_error(id, "a trigger term is a spec function call, a callable "
                                      "contract, an element or a field; connectives, "
                                      "comparisons and arithmetic cannot guide instantiation");
                }
                if (triggers_.back().size() >= 8) {
                    trigger_error(id, "at most 8 trigger terms per quantifier");
                }
                triggers_.back().push_back(term);
                return term;
            }
            static constexpr std::string_view memory_names[] = {
                "raw_readable", "raw_writable", "raw_initialized", "raw_bytes",
                "raw_derived",  "raw_disjoint", "raw_aligned",     "raw_live"};
            auto raw = std::find(std::begin(memory_names), std::end(memory_names), callee);
            if (raw != std::end(memory_names)) {
                if (!function().executable || function().requirement) {
                    fail(id, "raw memory predicates require a concrete executable contract");
                }
                auto kind = static_cast<RawPredicate>(raw - memory_names);
                unsigned arity = kind == RawPredicate::Live       ? 1
                                 : kind == RawPredicate::Aligned  ? 2
                                 : kind == RawPredicate::Disjoint ? 4
                                                                  : 3;
                if (arguments.size() != arity) {
                    fail(id, callee + " requires " + std::to_string(arity) + " arguments");
                }
                for (size_t i = 0; i < arguments.size(); ++i) {
                    auto arg = arguments[i];
                    auto value = expression(node(arg).operand());
                    auto type = p_.expressions[value.value].type;
                    if (i == 0 || (i == 1 && kind == RawPredicate::Derived) ||
                        (i == 2 && kind == RawPredicate::Disjoint)) {
                        auto t = native_type(type);
                        if (!t || c_.semantics.types[t].kind != sem::TypeKind::Pointer) {
                            fail(arg, callee + " requires a raw pointer here");
                        }
                        if (kind == RawPredicate::Writable &&
                            !c_.semantics.types.pointer(t).writable) {
                            fail(arg, "raw_writable requires a mutable pointer");
                        }
                    } else if (!integer(type)) {
                        fail(arg, callee + " requires an integer byte offset, count or alignment");
                    }
                    result.arguments.push_back(value);
                }
                result.kind = ExprKind::RawMemory;
                result.index = static_cast<uint32_t>(kind);
                result.type =
                    kind == RawPredicate::Bytes
                        ? p_.type({TypeKind::Sequence, {}, native(sem::builtin(mir::Builtin::U8))})
                        : bool_type;
                return add(std::move(result));
            }
            if (callee == "old" || callee == "snapshot" || callee == "MathInt") {
                if (arguments.size() != 1) {
                    fail(id, callee + " requires one argument");
                }
                if (callee == "old" && !postcondition_ && !asm_loop_) {
                    fail(id, "old is restricted to postconditions; use a ghost snapshot elsewhere");
                }
                auto value = expression(node(arguments[0]).operand());
                auto type = p_.expressions[value.value].type;
                result.arguments = {value};
                result.type = type;
                if (callee == "old") {
                    result.kind = ExprKind::Old;
                }
                if (callee == "snapshot") {
                    result.kind = ExprKind::Snapshot;
                    result.type = p_.type({TypeKind::Sequence, {}, element(type, id)});
                }
                if (callee == "MathInt") {
                    if (!integer(type) && !character(type)) {
                        fail(id, "MathInt requires an integer");
                    }
                    if (node(arguments[0]).name) {
                        conversion_label(arguments[0], node(arguments[0]).operand(), "MathInt");
                    }
                    result.kind = ExprKind::Cast;
                    result.type = math_type;
                }
                return add(std::move(result));
            }
            auto cast = c_.semantics.types.named(callee);
            if (cast && (c_.semantics.types.integer(cast) ||
                         c_.semantics.types[cast].kind == sem::TypeKind::Char)) {
                if (arguments.size() != 1) {
                    fail(id, "numeric conversion requires one argument");
                }
                auto operand = node(arguments[0]).operand();
                bool truncating = name(node(arguments[0]).name) == "truncating";
                if (node(arguments[0]).name && !truncating) {
                    conversion_label(arguments[0], operand, callee);
                }
                auto value = expression(operand);
                if (!integer(p_.expressions[value.value].type) &&
                    !character(p_.expressions[value.value].type)) {
                    fail(id, "numeric conversion requires an integer");
                }
                if (truncating && (c_.semantics.types[cast].kind == sem::TypeKind::Char ||
                                   character(p_.expressions[value.value].type))) {
                    fail(id, "a truncating conversion keeps the low bits of an integer; convert "
                             "to or from Char with a checked conversion");
                }
                result.kind = ExprKind::Cast;
                result.type = native(cast);
                result.arguments = {value};
                result.index = truncating ? 1 : 0;
                return add(std::move(result));
            }
            if (auto record = c_.semantics.types.named(qualified(callee, id));
                record && c_.semantics.types[record].kind == sem::TypeKind::Record &&
                c_.semantics.types[record].declaration &&
                node(c_.semantics.types[record].declaration).kind == NodeKind::Struct) {
                auto contextual_type = expected ? native_type(expected) : sem::TypeId{};
                if (record == c_.semantics.index_definition && contextual_type &&
                    c_.semantics.types[contextual_type].definition == record) {
                    return native_record(id, contextual_type);
                }
                return native_record(id, record);
            }
            auto found = p_.names.find(qualified(callee, id));
            if (found == p_.names.end() ||
                p_.functions[found->second.value].mode == Mode::Executable) {
                fail(id, "specifications can call only spec functions; proof calls belong in proof "
                         "code");
            }
            const auto& target = p_.functions[found->second.value];
            visible(target.declaration, id);
            if (c_.models && generated_models_.contains(found->second.value)) {
                c_.models->references[syntax.callee().value] = target.declaration;
            }
            if (target.mode == Mode::Proof &&
                (!proof_call || function().mode == Mode::Specification)) {
                fail(id, "a proof function cannot be used as a specification expression");
            }
            if (arguments.size() != target.parameters.size()) {
                fail(id, "logical call argument count does not match");
            }
            for (size_t i = 0; i < arguments.size(); ++i) {
                auto label = name(node(arguments[i]).name);
                if (label != (target.labels[i] == "_" ? "" : target.labels[i])) {
                    fail(arguments[i], "logical call argument label does not match");
                }
            }
            std::set<uint32_t> generics;
            for (auto generic : target.generics) {
                generics.insert(generic.value);
            }
            sem::Substitution bindings;
            std::vector<ExprId> values(arguments.size());
            for (bool contextual_pass : {false, true}) {
                for (size_t i = 0; i < arguments.size(); ++i) {
                    auto operand = node(arguments[i]).operand();
                    if (generics.empty() ? contextual_pass
                                         : contextual(operand) != contextual_pass) {
                        continue;
                    }
                    auto parameter = p_.variables[target.parameters[i].value].type;
                    std::set<uint32_t> unbound;
                    for (auto generic : generics) {
                        if (!bindings.contains(generic)) {
                            unbound.insert(generic);
                        }
                    }
                    auto expected_type =
                        mentions(parameter, unbound) ? TypeId{} : substitute(parameter, bindings);
                    values[i] = expression(operand, expected_type);
                    if (span_parameters_.contains(target.parameters[i].value)) {
                        values[i] = snapshotted(values[i], arguments[i]);
                    }
                    if (generics.empty()) {
                        continue;
                    }
                    if (auto problem = unify(parameter, p_.expressions[values[i].value].type,
                                             generics, bindings);
                        !problem.empty()) {
                        generic_error(arguments[i], problem);
                    }
                }
            }
            for (auto generic : target.generics) {
                if (!bindings.contains(generic.value)) {
                    generic_error(
                        id, "cannot infer '" + c_.semantics.types.parameter(generic).display_name +
                                "' for '" + target.name + "'; it must occur in a parameter type");
                }
                result.type_arguments.push_back(bindings.at(generic.value).type);
            }
            for (size_t i = 0; i < arguments.size(); ++i) {
                auto parameter = p_.variables[target.parameters[i].value].type;
                expect(values[i], generics.empty() ? parameter : substitute(parameter, bindings),
                       arguments[i]);
                result.arguments.push_back(values[i]);
            }
            result.kind = ExprKind::Call;
            result.function = found->second;
            result.type = generics.empty() ? target.result : substitute(target.result, bindings);
            function().dependencies.push_back(found->second);
            if (!generics.empty()) {
                generic_calls_.push_back(
                    {function_.value, found->second.value, result.type_arguments, id});
            }
            return add(std::move(result));
        }
        default:
            fail(id, "this expression is not supported in logical specifications");
        }
    }
    StmtId statement(NodeId id) {
        Depth depth(*this, id);
        checked_ghost_.insert(id.value);
        auto syntax = node(id);
        Statement result;
        result.span = syntax.span;
        switch (syntax.kind) {
        case NodeKind::Block:
        case NodeKind::ProofBlock:
            result.kind = StmtKind::Block;
            scopes_.emplace_back();
            for (auto child :
                 c_.ast.children(syntax.kind == NodeKind::Block ? id : syntax.body())) {
                result.children.push_back(statement(child));
            }
            scopes_.pop_back();
            break;
        case NodeKind::Binding: {
            if (syntax.binding_pattern()) {
                fail(id, "destructure logical values with field selections");
            }
            auto type = syntax.annotation() ? annotation(syntax.annotation()) : TypeId{};
            auto value = expression(syntax.initializer(), type);
            if (type) {
                expect(value, type, id);
            } else {
                type = p_.expressions[value.value].type;
            }
            if (type == void_type) {
                fail(id, "ghost variables cannot store Void");
            }
            if (function().mode == Mode::Specification && (syntax.marks & Mutable)) {
                fail(id, "spec functions are immutable");
            }
            result.kind = StmtKind::Let;
            result.expression = value;
            result.variable =
                variable(name(syntax.name), type, syntax.span, syntax.marks & Mutable);
            Expression reference;
            reference.kind = ExprKind::Variable;
            reference.type = type;
            reference.variable = result.variable;
            reference.span = syntax.span;
            bind(name(syntax.name), add(std::move(reference)), id);
            break;
        }
        case NodeKind::Assign: {
            auto lhs = expression(syntax.lhs());
            auto reference = p_.expressions[lhs.value];
            if (reference.kind != ExprKind::Variable ||
                !p_.variables[reference.variable.value].mutable_variable ||
                function().mode == Mode::Specification) {
                fail(id, "proof code can assign only mutable ghost variables");
            }
            if (syntax.op != TokenKind::Equal) {
                fail(id, "use an explicit expression for ghost assignment");
            }
            result.kind = StmtKind::Assign;
            result.variable = reference.variable;
            result.expression = expression(syntax.rhs(), reference.type);
            expect(result.expression, reference.type, id);
            break;
        }
        case NodeKind::ExpressionStatement: {
            auto expr = node(syntax.operand());
            if (expr.kind == NodeKind::Call && spelling(expr.callee()) == "reveal") {
                auto args = c_.ast.children(syntax.operand());
                if (function().mode == Mode::Specification) {
                    unfolding_error(id, "reveal belongs in proof code, not specification bodies");
                }
                if (args.empty() || args.size() > 2 || node(args[0]).name ||
                    (args.size() == 2 && node(args[1]).name)) {
                    unfolding_error(id, "use reveal(f) or reveal(f, N) with N from 0 to 64");
                }
                auto target = p_.names.find(qualified(spelling(node(args[0]).operand()), id));
                if (target == p_.names.end() ||
                    p_.functions[target->second.value].mode != Mode::Specification) {
                    unfolding_error(args[0], "reveal names a spec function");
                }
                visible(p_.functions[target->second.value].declaration, id);
                result.kind = StmtKind::Reveal;
                result.function = target->second;
                result.fuel = 1;
                if (args.size() == 2) {
                    auto literal = node(node(args[1]).operand());
                    auto amount = fuel_amount(literal.kind == NodeKind::Integer ? name(literal.name)
                                                                                : std::string());
                    if (!amount) {
                        unfolding_error(args[1], "reveal fuel must be a literal from 0 to 64");
                    }
                    result.fuel = *amount;
                }
            } else if (expr.kind == NodeKind::Call && spelling(expr.callee()) == "assert") {
                auto args = c_.ast.children(syntax.operand());
                if (args.size() != 1) {
                    fail(id, "logical assert requires one Boolean argument");
                }
                result.kind = StmtKind::Assert;
                result.expression = expression(node(args[0]).operand(), bool_type);
                expect(result.expression, bool_type, id);
            } else {
                result.kind = StmtKind::Call;
                result.expression = expression(syntax.operand(), {}, true);
                if (p_.expressions[result.expression.value].kind != ExprKind::Call) {
                    fail(id, "expected a logical function call");
                }
            }
            break;
        }
        case NodeKind::If:
            result.kind = StmtKind::If;
            if (node(syntax.condition()).kind == NodeKind::ConditionList) {
                // `if let` / `if case`: bindings are visible in the first branch only.
                scopes_.emplace_back();
                result.expression = condition_list(syntax.condition());
                result.children.push_back(statement(syntax.body()));
                scopes_.pop_back();
            } else {
                result.expression = expression(syntax.condition(), bool_type);
                expect(result.expression, bool_type, id);
                result.children.push_back(statement(syntax.body()));
            }
            if (syntax.else_body()) {
                result.children.push_back(statement(syntax.else_body()));
            }
            break;
        case NodeKind::Switch: {
            result.kind = StmtKind::Block;
            auto value = expression(syntax.operand());
            auto type = p_.expressions[value.value].type;
            if (p_.types[type.value].kind == TypeKind::Enum) {
                return model_switch_statement(id, value);
            }
            auto native = native_type(type);
            if (!native || c_.semantics.types[native].kind != sem::TypeKind::Enum) {
                fail(id, "logical switch requires an enum");
            }
            auto variants = c_.semantics.types.enumeration(native).variants;
            auto subject = variable("$switch", type, syntax.span);
            Statement save;
            save.kind = StmtKind::Let;
            save.span = syntax.span;
            save.variable = subject;
            save.expression = value;
            result.children.push_back(add(std::move(save)));
            Expression reference;
            reference.kind = ExprKind::Variable;
            reference.type = type;
            reference.variable = subject;
            reference.span = syntax.span;
            auto selected = add(std::move(reference));
            std::vector<std::pair<ExprId, StmtId>> arms;
            std::set<uint32_t> covered;
            StmtId fallback;
            for (auto arm : c_.ast.children(id)) {
                scopes_.emplace_back();
                Statement block;
                block.kind = StmtKind::Block;
                block.span = node(arm).span;
                ExprId condition;
                if (auto pattern = logical_pattern(arm)) {
                    auto found =
                        std::find_if(variants.begin(), variants.end(), [&](const auto& variant) {
                            return variant.name == name(node(pattern).name);
                        });
                    if (found == variants.end()) {
                        fail(pattern, "unknown enum pattern");
                    }
                    auto index = static_cast<uint32_t>(found - variants.begin());
                    if (!covered.insert(index).second || fallback) {
                        fail(pattern, "duplicate or unreachable enum pattern");
                    }
                    Expression test;
                    test.kind = ExprKind::IsVariant;
                    test.type = bool_type;
                    test.span = node(pattern).span;
                    test.index = index;
                    test.arguments = {selected};
                    condition = add(std::move(test));
                    auto fields = c_.semantics.types.record(found->payload).fields;
                    std::vector<NodeId> bindings(fields.size());
                    auto arguments = c_.ast.children(pattern);
                    if (arguments.size() != fields.size()) {
                        fail(pattern, "enum pattern payload count does not match");
                    }
                    bool labeled = false, positional = false;
                    for (uint32_t i = 0; i < arguments.size(); ++i) {
                        auto child = arguments[i];
                        auto field = node(child);
                        auto slot = i;
                        if (field.kind == NodeKind::PatternField) {
                            child = field.operand();
                            if (field.name) {
                                labeled = true;
                                auto label =
                                    std::find(found->payload_labels.begin(),
                                              found->payload_labels.end(), name(field.name));
                                if (label == found->payload_labels.end()) {
                                    fail(arguments[i], "unknown enum payload label");
                                }
                                slot = static_cast<uint32_t>(label - found->payload_labels.begin());
                            } else {
                                positional = true;
                            }
                        } else {
                            positional = true;
                        }
                        if (bindings[slot]) {
                            fail(arguments[i], "duplicate enum payload pattern");
                        }
                        bindings[slot] = child;
                    }
                    if (labeled && positional) {
                        fail(pattern, "label every enum payload pattern or none of them");
                    }
                    Expression payload;
                    payload.kind = ExprKind::Payload;
                    payload.type = this->native(found->payload);
                    payload.index = index;
                    payload.arguments = {selected};
                    payload.span = node(pattern).span;
                    auto data = add(std::move(payload));
                    for (uint32_t i = 0; i < fields.size(); ++i) {
                        if (node(bindings[i]).kind == NodeKind::PatternWildcard) {
                            continue;
                        }
                        if (node(bindings[i]).marks & Mutable) {
                            fail(bindings[i], "logical pattern bindings are immutable");
                        }
                        auto t = this->native(fields[i].type);
                        Expression field;
                        field.kind = ExprKind::Field;
                        field.type = t;
                        field.index = i;
                        field.arguments = {data};
                        field.span = node(bindings[i]).span;
                        auto init = add(std::move(field));
                        auto local =
                            variable(name(node(bindings[i]).name), t, node(bindings[i]).span);
                        Statement binding;
                        binding.kind = StmtKind::Let;
                        binding.variable = local;
                        binding.expression = init;
                        binding.span = node(bindings[i]).span;
                        block.children.push_back(add(std::move(binding)));
                        Expression ref;
                        ref.kind = ExprKind::Variable;
                        ref.type = t;
                        ref.variable = local;
                        ref.span = node(bindings[i]).span;
                        bind(name(node(bindings[i]).name), add(std::move(ref)), bindings[i]);
                    }
                } else if (fallback) {
                    fail(arm, "duplicate logical default case");
                }
                block.children.push_back(statement(node(arm).body()));
                auto body = add(std::move(block));
                if (condition) {
                    arms.push_back({condition, body});
                } else {
                    fallback = body;
                }
                scopes_.pop_back();
            }
            if (!fallback) {
                if (covered.size() != variants.size()) {
                    fail(id, "logical switch must cover every enum case");
                }
                Expression no;
                no.kind = ExprKind::Boolean;
                no.type = bool_type;
                no.literal = "false";
                no.span = syntax.span;
                Statement unreachable;
                unreachable.kind = StmtKind::Assert;
                unreachable.span = syntax.span;
                unreachable.expression = add(std::move(no));
                fallback = add(std::move(unreachable));
            }
            for (auto arm = arms.rbegin(); arm != arms.rend(); ++arm) {
                Statement branch;
                branch.kind = StmtKind::If;
                branch.span = syntax.span;
                branch.expression = arm->first;
                branch.children = {arm->second, fallback};
                fallback = add(std::move(branch));
            }
            result.children.push_back(fallback);
            break;
        }
        case NodeKind::While:
            if (function().mode == Mode::Specification) {
                fail(id, "spec functions use terminating recursion, not mutable loops");
            }
            result.kind = StmtKind::While;
            result.expression = expression(syntax.condition(), bool_type);
            expect(result.expression, bool_type, id);
            loop_contracts(id, result.invariants, result.decreases);
            result.children.push_back(statement(syntax.body()));
            break;
        case NodeKind::Return:
            if (syntax.modifiers & Become) {
                fail(id, "proof code cannot make a tail call; use return");
            }
            if (!logical_body_) {
                fail(id, "return cannot escape a proof block");
            }
            result.kind = StmtKind::Return;
            if (syntax.operand()) {
                result.expression = expression(syntax.operand(), function().result);
                expect(result.expression, function().result, id);
            } else if (function().result != void_type) {
                fail(id, "logical return value is required");
            }
            break;
        default:
            fail(id, "proof code permits only ghost bindings, assertions, calls and structured "
                     "control flow");
        }
        return add(std::move(result));
    }
    void loop_contracts(NodeId id, std::vector<ExprId>& invariants,
                        std::vector<ExprId>& decreases) {
        for (auto clause : c_.ast.children(node(id).contracts)) {
            for (auto expr : c_.ast.children(clause)) {
                bool invariant = name(node(clause).name) == "invariant";
                auto value = expression(expr, invariant ? bool_type : TypeId{});
                if (invariant) {
                    expect(value, bool_type, expr);
                    invariants.push_back(value);
                } else {
                    if (!integer(p_.expressions[value.value].type)) {
                        fail(expr, "decreasing measures must be integers");
                    }
                    decreases.push_back(value);
                }
            }
        }
    }
    // The loop clauses at the labels of every asm block under a statement.
    AsmLoop* asm_loop_ = nullptr;
    const std::vector<sem::Module::AsmLoopRegister>* asm_registers_ = nullptr;
    void asm_loops(NodeId id, unsigned depth = 0) {
        if (!id || depth > 256) {
            return;
        }
        const auto syntax = node(id);
        if (syntax.kind == NodeKind::Closure || syntax.kind == NodeKind::Function) {
            return;
        }
        if (syntax.kind == NodeKind::AsmBlock) {
            // The emitted block identifies the actual labels, including separate
            // cloned labels for each fragment call and only selected const arms.
            auto block = c_.semantics.asm_blocks.find(id.value);
            if (block == c_.semantics.asm_blocks.end()) {
                return;
            }
            for (const auto& expansion : block->second.loops) {
                if (!expansion.contract) {
                    continue;
                }
                NodeId label{expansion.contract};
                AsmLoop loop;
                loop.span = node(label).span;
                asm_loop_ = &loop;
                asm_registers_ = &c_.semantics.asm_loop_registers.at(label.value);
                scopes_.emplace_back();
                loop_contracts(label, loop.invariants, loop.decreases);
                scopes_.pop_back();
                asm_loop_ = nullptr;
                asm_registers_ = nullptr;
                p_.bodies[function().executable.value].asm_loops[label.value] = std::move(loop);
            }
            return;
        }
        std::vector<NodeId> children;
        c_.ast.for_each_child(id, [&](NodeId child) { children.push_back(child); });
        for (auto child : children) {
            asm_loops(child, depth + 1);
        }
    }
    void runtime_binding(NodeId id) {
        const auto& runtime = c_.semantics.functions[function().executable.value];
        auto found = runtime.bindings.find(id.value);
        if (found == runtime.bindings.end()) {
            return;
        }
        const auto& local = runtime.locals[found->second];
        Expression reference;
        reference.kind = ExprKind::Local;
        reference.type = native(local.type);
        reference.index = found->second;
        reference.span = local.span;
        bind(name(local.name), add(std::move(reference)), id);
    }
    void runtime_pattern(NodeId id) {
        if (node(id).kind == NodeKind::PatternField) {
            runtime_pattern(node(id).operand());
            return;
        }
        if (node(id).kind == NodeKind::PatternBinding) {
            runtime_binding(id);
            return;
        }
        if (node(id).kind == NodeKind::PatternConstructor ||
            node(id).kind == NodeKind::PatternTuple) {
            for (auto child : c_.ast.children(id)) {
                runtime_pattern(child);
            }
        }
    }
    void runtime_conditions(NodeId id) {
        if (id && node(id).kind == NodeKind::ConditionList) {
            for (auto item : c_.ast.children(id)) {
                if (node(item).kind == NodeKind::PatternTest) {
                    runtime_pattern(node(item).lhs());
                }
            }
        }
    }
    void simple_pattern(NodeId pattern, NodeId where) {
        bool simple =
            node(pattern).kind == NodeKind::PatternConstructor && !node(pattern).annotation();
        for (auto child : simple ? c_.ast.children(pattern) : std::span<const NodeId>{}) {
            if (node(child).kind == NodeKind::PatternField) {
                child = node(child).operand();
            }
            simple = simple && (node(child).kind == NodeKind::PatternBinding ||
                                node(child).kind == NodeKind::PatternWildcard);
        }
        if (!simple) {
            fail(where, "logical patterns are one '.case(bindings)' pattern without 'where'");
        }
    }
    bool native_enum(ExprId subject, NodeId where) {
        auto type = p_.expressions[subject.value].type;
        if (p_.types[type.value].kind == TypeKind::Enum) {
            return false;
        }
        auto native = native_type(type);
        if (!native || c_.semantics.types[native].kind != sem::TypeKind::Enum) {
            fail(where, "logical case tests and switch values require an enum");
        }
        return true;
    }
    // A case pattern on an enum value as an expression: the case test, with each binding
    // bound in the current scope to its payload field, which the verifier reads only
    // where the test holds (a `variant` obligation otherwise). `variant` receives the
    // native case index, `tag` a logical enum's case.
    ExprId case_test(NodeId pattern, ExprId subject, NodeId where, uint32_t* variant = nullptr,
                     std::string* tag = nullptr) {
        simple_pattern(pattern, where);
        if (!native_enum(subject, where)) {
            ModelPath path;
            path.guard = model_boolean(true, node(pattern).span);
            auto found = model_outcome(pattern, subject, path);
            if (tag) {
                *tag = found;
            }
            for (auto& [spelling, value] : path.locals) {
                bind(spelling, value, pattern);
            }
            return path.guard;
        }
        auto type = p_.expressions[subject.value].type;
        const auto variants = c_.semantics.types.enumeration(native_type(type)).variants;
        auto found = std::find_if(variants.begin(), variants.end(), [&](const auto& candidate) {
            return candidate.name == name(node(pattern).name);
        });
        if (found == variants.end()) {
            fail(pattern, "unknown enum pattern");
        }
        auto index = static_cast<uint32_t>(found - variants.begin());
        if (variant) {
            *variant = index;
        }
        Expression test;
        test.kind = ExprKind::IsVariant;
        test.type = bool_type;
        test.span = node(pattern).span;
        test.index = index;
        test.arguments = {subject};
        auto result = add(std::move(test));
        auto fields = c_.semantics.types.record(found->payload).fields;
        auto arguments = c_.ast.children(pattern);
        if (arguments.size() != fields.size()) {
            fail(pattern, "enum pattern payload count does not match");
        }
        std::vector<NodeId> bindings(fields.size());
        bool labeled = false, positional = false;
        for (uint32_t i = 0; i < arguments.size(); ++i) {
            auto child = arguments[i];
            auto slot = i;
            if (node(child).kind == NodeKind::PatternField && node(child).name) {
                labeled = true;
                auto label = std::find(found->payload_labels.begin(), found->payload_labels.end(),
                                       name(node(child).name));
                if (label == found->payload_labels.end()) {
                    fail(arguments[i], "unknown enum payload label");
                }
                slot = static_cast<uint32_t>(label - found->payload_labels.begin());
            } else {
                positional = true;
            }
            if (node(child).kind == NodeKind::PatternField) {
                child = node(child).operand();
            }
            if (bindings[slot]) {
                fail(arguments[i], "duplicate enum payload pattern");
            }
            bindings[slot] = child;
        }
        if (labeled && positional) {
            fail(pattern, "label every enum payload pattern or none of them");
        }
        Expression payload;
        payload.kind = ExprKind::Payload;
        payload.type = native(found->payload);
        payload.index = index;
        payload.arguments = {subject};
        payload.span = node(pattern).span;
        auto data = add(std::move(payload));
        for (uint32_t i = 0; i < fields.size(); ++i) {
            if (node(bindings[i]).kind == NodeKind::PatternWildcard) {
                continue;
            }
            if (node(bindings[i]).marks & Mutable) {
                fail(bindings[i], "logical pattern bindings are immutable");
            }
            Expression field;
            field.kind = ExprKind::Field;
            field.type = native(fields[i].type);
            field.index = i;
            field.arguments = {data};
            field.span = node(bindings[i]).span;
            bind(name(node(bindings[i]).name), add(std::move(field)), bindings[i]);
        }
        return result;
    }
    ExprId condition_list(NodeId list) {
        ExprId result;
        for (auto item : c_.ast.children(list)) {
            ExprId test;
            if (node(item).kind == NodeKind::PatternTest) {
                test = case_test(node(item).lhs(), expression(node(item).rhs()), item);
            } else {
                test = expression(item, bool_type);
                expect(test, bool_type, item);
            }
            if (!result) {
                result = test;
                continue;
            }
            Expression both;
            both.kind = ExprKind::Binary;
            both.op = TokenKind::AndAnd;
            both.type = bool_type;
            both.span = node(item).span;
            both.arguments = {result, test};
            result = add(std::move(both));
        }
        return result;
    }
    NodeId branch_value(NodeId body, const char* construct) {
        auto statements = c_.ast.children(body);
        if (statements.size() != 1 || node(statements[0]).kind != NodeKind::ExpressionStatement) {
            fail(body, std::string("a specification '") + construct + "' branch holds one value");
        }
        return node(statements[0]).operand();
    }
    ExprId switch_value(NodeId id, TypeId expected) {
        auto subject = expression(node(id).operand());
        const bool native_cases = native_enum(subject, id);
        const auto type = p_.expressions[subject.value].type;
        struct Arm {
            ExprId condition, value;
        };
        auto arms_of = [&](TypeId wanted) {
            std::vector<Arm> arms;
            std::set<uint32_t> covered;
            std::set<std::string> tags;
            bool fallback = false;
            for (auto arm : c_.ast.children(id)) {
                auto patterns = c_.ast.children(arm);
                if (patterns.size() > 1 || node(arm).pattern_guard()) {
                    fail(arm, "logical switch arms support one '.case(bindings)' pattern "
                              "without 'where'");
                }
                if (fallback) {
                    fail(arm, "a logical switch value's default case comes last");
                }
                scopes_.emplace_back();
                Arm result;
                if (patterns.empty()) {
                    if (!native_cases) {
                        fail(arm, "logical outcome switches use one explicit case per arm");
                    }
                    fallback = true;
                } else {
                    uint32_t variant = 0;
                    std::string tag;
                    result.condition = case_test(patterns[0], subject, arm, &variant, &tag);
                    if (native_cases ? !covered.insert(variant).second : !tags.insert(tag).second) {
                        fail(patterns[0], "duplicate or unreachable enum pattern");
                    }
                }
                result.value = expression(branch_value(node(arm).body(), "switch"), wanted);
                scopes_.pop_back();
                arms.push_back(result);
            }
            if (arms.empty()) {
                fail(id, "a logical switch value needs a case");
            }
            if (!fallback) {
                if (native_cases) {
                    if (covered.size() !=
                        c_.semantics.types.enumeration(native_type(type)).variants.size()) {
                        fail(id, "a logical switch value must cover every enum case");
                    }
                } else {
                    model_exhaustive(type, tags.size(), id);
                }
            }
            return arms;
        };
        auto arms = arms_of(expected);
        // Unsuffixed literal cases take the type of the first other case.
        TypeId common = p_.expressions[arms.front().value.value].type;
        for (const auto& arm : arms) {
            if (p_.expressions[arm.value.value].kind != ExprKind::Integer) {
                common = p_.expressions[arm.value.value].type;
                break;
            }
        }
        if (std::any_of(arms.begin(), arms.end(), [&](const Arm& arm) {
                return p_.expressions[arm.value.value].type != common;
            })) {
            arms = arms_of(common);
        }
        auto value = arms.back().value;
        for (size_t i = arms.size() - 1; i > 0; --i) {
            expect(arms[i - 1].value, common, id);
            Expression choice;
            choice.kind = ExprKind::Conditional;
            choice.type = common;
            choice.span = node(id).span;
            choice.arguments = {arms[i - 1].condition, arms[i - 1].value, value};
            value = add(std::move(choice));
        }
        expect(value, common, id);
        return value;
    }
    NodeId logical_pattern(NodeId arm) {
        auto alternatives = c_.ast.children(arm);
        if (alternatives.empty()) {
            return {};
        }
        auto pattern = alternatives[0];
        bool simple = alternatives.size() == 1 && !node(arm).pattern_guard() &&
                      node(pattern).kind == NodeKind::PatternConstructor &&
                      !node(pattern).annotation();
        for (auto child : simple ? c_.ast.children(pattern) : std::span<const NodeId>{}) {
            if (node(child).kind == NodeKind::PatternField) {
                child = node(child).operand();
            }
            simple = simple && (node(child).kind == NodeKind::PatternBinding ||
                                node(child).kind == NodeKind::PatternWildcard);
        }
        if (!simple) {
            fail(arm, "logical switch arms support one '.case(bindings)' pattern without 'where'");
        }
        return pattern;
    }
    void runtime_body(NodeId id) {
        Depth depth(*this, id);
        const auto syntax = node(id);
        auto& body = p_.bodies[function().executable.value];
        if ((syntax.modifiers & CompileTime) &&
            (syntax.kind == NodeKind::If || syntax.kind == NodeKind::For)) {
            deferred_regions_.push_back(syntax.span);
            if (auto found = c_.metaprogramming.expansions.find(id.value);
                found != c_.metaprogramming.expansions.end()) {
                for (auto expanded : found->second.bodies) {
                    runtime_body(expanded);
                }
            }
            return;
        }
        if (syntax.kind == NodeKind::ProofBlock ||
            (syntax.kind == NodeKind::Binding && (syntax.modifiers & Ghost))) {
            body.source_checkpoints[id.value] = statement(id);
            return;
        }
        switch (syntax.kind) {
        case NodeKind::Block:
        case NodeKind::If:
        case NodeKind::Guard:
        case NodeKind::While:
        case NodeKind::For:
        case NodeKind::Switch:
        case NodeKind::Unsafe:
        case NodeKind::Defer:
        case NodeKind::Provide:
        case NodeKind::Scratch:
        case NodeKind::ExtentBlock:
            break; // Their statements are visited one by one below.
        default:
            asm_loops(id);
        }
        if (syntax.kind == NodeKind::Binding) {
            if (auto pattern = syntax.binding_pattern()) {
                runtime_pattern(pattern);
            } else {
                runtime_binding(id);
            }
        } else if (syntax.kind == NodeKind::Block) {
            scopes_.emplace_back();
            for (auto child : c_.ast.children(id)) {
                runtime_body(child);
            }
            scopes_.pop_back();
        } else if (syntax.kind == NodeKind::If) {
            scopes_.emplace_back();
            runtime_conditions(syntax.condition());
            runtime_body(syntax.body());
            scopes_.pop_back();
            if (syntax.else_body()) {
                runtime_body(syntax.else_body());
            }
        } else if (syntax.kind == NodeKind::Guard) {
            runtime_body(syntax.else_body());
            runtime_conditions(syntax.condition());
        } else if (syntax.kind == NodeKind::While || syntax.kind == NodeKind::For) {
            if (syntax.kind == NodeKind::For && (syntax.marks & Mutable)) {
                fail(id, "verified range loops require an immutable binding");
            }
            if (auto expanded = c_.semantics.iteration_bodies.find(id.value);
                expanded != c_.semantics.iteration_bodies.end()) {
                NodeId index;
                for (auto child : c_.ast.children(expanded->second)) {
                    if (node(child).kind == NodeKind::For) {
                        index = child;
                    }
                }
                if (!index) {
                    fail(id, "collection iteration is not supported in verified functions; "
                             "spans and fixed arrays are");
                    return;
                }
                contract_sources_[index.value] = id;
                runtime_body(expanded->second);
                return;
            }
            scopes_.emplace_back();
            if (syntax.kind == NodeKind::For) {
                runtime_binding(id);
            } else {
                runtime_conditions(syntax.condition());
            }
            Loop loop;
            loop.span = syntax.span;
            auto source = contract_sources_.find(id.value);
            loop_contracts(source == contract_sources_.end() ? id : source->second, loop.invariants,
                           loop.decreases);
            if (source != contract_sources_.end()) {
                checked_ghost_.insert(source->second.value);
            }
            body.loops[id.value] = std::move(loop);
            checked_ghost_.insert(id.value);
            runtime_body(syntax.body());
            scopes_.pop_back();
        } else if (syntax.kind == NodeKind::Switch) {
            for (auto arm : c_.ast.children(id)) {
                scopes_.emplace_back();
                for (auto alternative : c_.ast.children(arm)) {
                    runtime_pattern(alternative);
                }
                runtime_body(node(arm).body());
                scopes_.pop_back();
            }
        } else if (syntax.kind == NodeKind::Unsafe || syntax.kind == NodeKind::Defer) {
            runtime_body(syntax.body());
        } else if (syntax.kind == NodeKind::Provide) {
            auto bindings = c_.ast.children(id);
            bool region_only =
                !bindings.empty() && std::all_of(bindings.begin(), bindings.end(), [&](NodeId b) {
                    auto effect = node(b).annotation();
                    return effect && node(effect).kind == NodeKind::Type &&
                           c_.atoms.get(node(effect).name) == "region" &&
                           !node(effect).children.count;
                });
            if (region_only) {
                runtime_body(syntax.body());
            } else {
                fail(id, "verified functions cannot install effect handlers yet");
            }
        } else if (syntax.kind == NodeKind::Scratch) {
            fail(id, "verified functions cannot use scratch blocks yet");
        } else if (syntax.kind == NodeKind::ExtentBlock) {
            if (auto expanded = c_.semantics.extent_expansions.find(id.value);
                expanded != c_.semantics.extent_expansions.end()) {
                runtime_body(expanded->second);
            } else {
                fail(id, "verified extent block has no checked expansion");
            }
        }
    }
    bool selected(NodeId id, bool& partial) {
        bool found = false;
        for (auto attribute : c_.ast.children(node(id).attributes)) {
            if (name(node(attribute).name) != "verify") {
                continue;
            }
            if (found) {
                fail(attribute, "duplicate verification selection");
            }
            found = true;
            auto args = c_.ast.children(attribute);
            if (!args.empty()) {
                if (args.size() != 1 || node(node(args[0]).operand()).kind != NodeKind::String ||
                    name(node(node(args[0]).operand()).name) != "partial" || node(args[0]).name) {
                    fail(attribute, "use @verify or @verify(\"partial\")");
                }
                partial = true;
            }
        }
        return found;
    }
    // Proof paths belong to the declaring source file, including dependency packages.
    // Collection validates metadata only; verification loads the selected alternative.
    void external_proof(NodeId id, Function& f) {
        bool found = false;
        for (auto attribute : c_.ast.children(node(id).attributes)) {
            auto spelling = name(node(attribute).name);
            if (spelling != "lean" && spelling != "proof") {
                continue;
            }
            auto invalid = [&](std::string message) {
                c_.diagnostics.error("E0404", node(attribute).span, std::move(message));
                throw InvalidSpecification{};
            };
            if (found) {
                invalid(spelling == "lean"
                            ? "duplicate @lean or conflicting external proof attributes"
                            : "duplicate or conflicting external proof attributes");
            }
            found = true;
            if (f.mode != Mode::Proof) {
                invalid("external proof attributes apply only to proof functions");
            }
            if (node(id).body()) {
                invalid("an external proof function has no body: its proof is a checked theorem");
            }
            auto args = c_.ast.children(attribute);
            if (args.empty() || (spelling == "lean" && args.size() != 1)) {
                invalid("use @lean(\"Proofs.lean\") or @proof(lean: \"Proofs.lean\", "
                        "hol4: \"ProofsScript.sml\")");
            }
            std::set<proof::Backend> seen;
            for (auto arg : args) {
                auto backend = spelling == "lean" ? std::optional(proof::Backend::Lean)
                                                  : proof::parse_backend(name(node(arg).name));
                if (!backend || (spelling == "lean" && node(arg).name) ||
                    node(node(arg).operand()).kind != NodeKind::String) {
                    invalid("proof bindings require named lean or hol4 relative file paths; "
                            "@lean accepts one relative path to a Lean file");
                }
                if (!seen.insert(*backend).second) {
                    invalid("duplicate proof backend '" +
                            std::string(proof::backend_name(*backend)) + "'");
                }
                std::filesystem::path path(name(node(node(arg).operand()).name));
                auto stem = path.stem().string();
                const auto extension = *backend == proof::Backend::Lean ? ".lean" : ".sml";
                bool identifier = !stem.empty() && !(stem[0] >= '0' && stem[0] <= '9');
                for (unsigned char ch : stem) {
                    identifier &= (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') ||
                                  (ch >= '0' && ch <= '9') || ch == '_';
                }
                if (path.is_absolute() || path.extension() != extension || !identifier ||
                    (*backend == proof::Backend::Hol4 &&
                     (!stem.ends_with("Script") || stem.size() <= 6))) {
                    if (spelling == "lean" && !identifier) {
                        invalid("the proof file stem must be a Lean identifier");
                    }
                    invalid("proof files require a relative path with a valid module name and "
                            "the backend's extension (.lean or Script.sml)");
                }
                if (stem == "Init" || stem == "Std" || stem == "Lean" || stem == "Lake" ||
                    stem.starts_with("Yugo")) {
                    invalid("'" + stem + "' is a reserved proof module name");
                }
                auto base =
                    std::filesystem::path(c_.sources.file(node(id).span.file).name).parent_path();
                auto resolved = (base / path).lexically_normal().string();
                if (spelling == "lean") {
                    f.lean_proof = std::move(resolved);
                    f.lean_span = node(attribute).span;
                } else {
                    f.external_proofs.push_back(
                        {*backend, std::move(resolved), node(attribute).span});
                }
            }
        }
    }
    [[noreturn]] void trigger_error(NodeId id, std::string message) {
        c_.diagnostics.error("E0410", node(id).span, std::move(message));
        throw InvalidSpecification{};
    }
    void mentioned(ExprId id, std::set<uint32_t>& variables) const {
        const auto& e = p_.expressions[id.value];
        if (e.kind == ExprKind::Variable) {
            variables.insert(e.variable.value);
        }
        for (auto argument : e.arguments) {
            mentioned(argument, variables);
        }
    }
    [[noreturn]] void generic_error(NodeId id, std::string message) {
        c_.diagnostics.error("E0412", node(id).span, std::move(message));
        throw InvalidSpecification{};
    }
    [[noreturn]] void witness_error(NodeId id, std::string message) {
        c_.diagnostics.error("E0413", node(id).span, std::move(message));
        throw InvalidSpecification{};
    }
    TypeId substitute(TypeId type, const sem::Substitution& bindings) {
        const auto logical = p_.types.at(type.value);
        if (logical.kind == TypeKind::Enum) {
            auto enumeration = p_.enumerations.at(logical.aggregate);
            for (auto& variant : enumeration.variants) {
                variant.payload = substitute(variant.payload, bindings);
            }
            return p_.enumeration(enumeration.name, std::move(enumeration.variants));
        }
        if (logical.kind == TypeKind::Record) {
            auto record = p_.records.at(logical.aggregate);
            for (auto& field : record.fields) {
                field.type = substitute(field.type, bindings);
            }
            return p_.record(record.name, std::move(record.fields));
        }
        if (logical.kind == TypeKind::Sequence) {
            return p_.type({TypeKind::Sequence, {}, substitute(logical.element, bindings)});
        }
        if (logical.kind != TypeKind::Native) {
            return type;
        }
        return native(c_.semantics.types.substitute(logical.native, bindings));
    }
    bool mentions(sem::TypeId type, const std::set<uint32_t>& parameters, unsigned depth = 0) {
        if (!type || depth > 64) {
            return depth > 64;
        }
        auto& types = c_.semantics.types;
        const auto& t = types[type];
        if (t.kind == sem::TypeKind::Parameter) {
            return parameters.contains(std::get<sem::ParameterId>(t.data).value);
        }
        if (t.definition) {
            return std::any_of(t.arguments.begin(), t.arguments.end(), [&](const auto& argument) {
                return mentions(argument.type, parameters, depth + 1);
            });
        }
        switch (t.kind) {
        case sem::TypeKind::Array:
            return mentions(types.array(type).element, parameters, depth + 1);
        case sem::TypeKind::Span:
            return mentions(types.span(type).element, parameters, depth + 1);
        case sem::TypeKind::Pointer:
        case sem::TypeKind::Reference:
            return mentions(types.pointer(type).element, parameters, depth + 1);
        case sem::TypeKind::Tuple: {
            const auto& fields = types.record(type).fields;
            return std::any_of(fields.begin(), fields.end(), [&](const auto& field) {
                return mentions(field.type, parameters, depth + 1);
            });
        }
        case sem::TypeKind::Enum: {
            // Optional and Result are structural: their payload tuples carry the types.
            const auto variants = types.enumeration(type).variants;
            return types.enumeration(type).family != mir::EnumFamily::User &&
                   std::any_of(variants.begin(), variants.end(), [&](const auto& variant) {
                       return mentions(variant.payload, parameters, depth + 1);
                   });
        }
        default:
            return false;
        }
    }
    bool mentions(TypeId type, const std::set<uint32_t>& parameters) {
        const auto& logical = p_.types.at(type.value);
        if (logical.kind == TypeKind::Enum) {
            const auto& variants = p_.enumerations.at(logical.aggregate).variants;
            return std::any_of(variants.begin(), variants.end(), [&](const auto& variant) {
                return mentions(variant.payload, parameters);
            });
        }
        if (logical.kind == TypeKind::Record) {
            const auto& fields = p_.records.at(logical.aggregate).fields;
            return std::any_of(fields.begin(), fields.end(),
                               [&](const auto& field) { return mentions(field.type, parameters); });
        }
        return logical.kind == TypeKind::Sequence ? mentions(logical.element, parameters)
                                                  : mentions(native_type(type), parameters);
    }
    std::string unify(sem::TypeId parameter, sem::TypeId argument,
                      const std::set<uint32_t>& generics, sem::Substitution& bindings,
                      unsigned depth = 0) {
        auto& types = c_.semantics.types;
        const auto& p = types[parameter];
        if (p.kind == sem::TypeKind::Parameter &&
            generics.contains(std::get<sem::ParameterId>(p.data).value)) {
            const auto& generic = types.parameter(std::get<sem::ParameterId>(p.data));
            if (!argument) {
                return "'" + generic.display_name +
                       "' must be a native value type; MathInt and Seq are not supported as "
                       "logical type arguments yet";
            }
            auto [found, inserted] = bindings.try_emplace(std::get<sem::ParameterId>(p.data).value,
                                                          sem::Argument{argument, {}});
            if (!inserted && found->second.type != argument) {
                return "'" + generic.display_name + "' cannot be both '" +
                       types[found->second.type].name + "' and '" + types[argument].name + "'";
            }
            return {};
        }
        const std::string mismatch = "argument type does not match the parameter type";
        if (!argument || depth > 64) {
            return mismatch;
        }
        if (parameter == argument) {
            return {};
        }
        const auto& a = types[argument];
        if (p.definition) {
            if (p.definition != a.definition || p.arguments.size() != a.arguments.size()) {
                return mismatch;
            }
            for (size_t i = 0; i < p.arguments.size(); ++i) {
                if (!p.arguments[i].type) {
                    if (p.arguments[i].size != a.arguments[i].size) {
                        return mismatch;
                    }
                } else if (auto problem = unify(p.arguments[i].type, a.arguments[i].type, generics,
                                                bindings, depth + 1);
                           !problem.empty()) {
                    return problem;
                }
            }
            return {};
        }
        if (p.kind != a.kind) {
            return mismatch;
        }
        switch (p.kind) {
        case sem::TypeKind::Array:
            if (!(types.array(parameter).count == types.array(argument).count)) {
                return mismatch;
            }
            return unify(types.array(parameter).element, types.array(argument).element, generics,
                         bindings, depth + 1);
        case sem::TypeKind::Span:
            if (types.span(parameter).writable != types.span(argument).writable) {
                return mismatch;
            }
            return unify(types.span(parameter).element, types.span(argument).element, generics,
                         bindings, depth + 1);
        case sem::TypeKind::Pointer:
        case sem::TypeKind::Reference:
            if (types.pointer(parameter).writable != types.pointer(argument).writable) {
                return mismatch;
            }
            return unify(types.pointer(parameter).element, types.pointer(argument).element,
                         generics, bindings, depth + 1);
        case sem::TypeKind::Tuple: {
            const auto pf = types.record(parameter).fields, af = types.record(argument).fields;
            if (pf.size() != af.size()) {
                return mismatch;
            }
            for (size_t i = 0; i < pf.size(); ++i) {
                if (auto problem = unify(pf[i].type, af[i].type, generics, bindings, depth + 1);
                    !problem.empty()) {
                    return problem;
                }
            }
            return {};
        }
        case sem::TypeKind::Enum: {
            // Optional and Result are structural enums of one family.
            const auto pv = types.enumeration(parameter).variants;
            const auto av = types.enumeration(argument).variants;
            if (types.enumeration(parameter).family == mir::EnumFamily::User ||
                types.enumeration(parameter).family != types.enumeration(argument).family ||
                pv.size() != av.size()) {
                return mismatch;
            }
            for (size_t i = 0; i < pv.size(); ++i) {
                if (pv[i].name != av[i].name) {
                    return mismatch;
                }
                if (auto problem =
                        unify(pv[i].payload, av[i].payload, generics, bindings, depth + 1);
                    !problem.empty()) {
                    return problem;
                }
            }
            return {};
        }
        default:
            return mismatch;
        }
    }
    std::string unify(TypeId parameter, TypeId argument, const std::set<uint32_t>& generics,
                      sem::Substitution& bindings) {
        const auto p = p_.types.at(parameter.value), a = p_.types.at(argument.value);
        if (p.kind == TypeKind::Enum && a.kind == TypeKind::Enum) {
            const auto& pv = p_.enumerations.at(p.aggregate);
            const auto& av = p_.enumerations.at(a.aggregate);
            if (pv.name != av.name || pv.variants.size() != av.variants.size()) {
                return "logical outcome types differ";
            }
            for (size_t i = 0; i < pv.variants.size(); ++i) {
                auto problem =
                    unify(pv.variants[i].payload, av.variants[i].payload, generics, bindings);
                if (!problem.empty()) {
                    return problem;
                }
            }
            return {};
        }
        if (p.kind == TypeKind::Record && a.kind == TypeKind::Record) {
            const auto& pf = p_.records.at(p.aggregate);
            const auto& af = p_.records.at(a.aggregate);
            if (pf.name != af.name || pf.fields.size() != af.fields.size()) {
                return "logical record types differ";
            }
            for (size_t i = 0; i < pf.fields.size(); ++i) {
                auto problem = unify(pf.fields[i].type, af.fields[i].type, generics, bindings);
                if (!problem.empty()) {
                    return problem;
                }
            }
            return {};
        }
        if (p.kind == TypeKind::Sequence) {
            return a.kind == TypeKind::Sequence ? unify(p.element, a.element, generics, bindings)
                                                : "argument type does not match the parameter type";
        }
        auto native_parameter = native_type(parameter);
        if (!native_parameter) {
            return parameter == argument ? "" : "argument type does not match the parameter type";
        }
        return unify(native_parameter, native_type(argument), generics, bindings);
    }
    bool contextual(NodeId id) const {
        const auto& syntax = node(id);
        if (syntax.kind == NodeKind::Integer || syntax.kind == NodeKind::Nil) {
            return true;
        }
        if (syntax.kind == NodeKind::Unary) {
            return contextual(syntax.operand());
        }
        auto member = syntax.kind == NodeKind::Call ? syntax.callee() : id;
        return node(member).kind == NodeKind::Member && !node(member).base();
    }
    [[noreturn]] void unfolding_error(NodeId id, std::string message) {
        c_.diagnostics.error("E0411", node(id).span, std::move(message));
        throw InvalidSpecification{};
    }
    bool reaches(uint32_t from, uint32_t to) const {
        std::vector<uint32_t> pending{from};
        std::set<uint32_t> seen;
        while (!pending.empty()) {
            auto next = pending.back();
            pending.pop_back();
            for (auto callee : p_.functions[next].dependencies) {
                if (callee.value == to) {
                    return true;
                }
                if (seen.insert(callee.value).second) {
                    pending.push_back(callee.value);
                }
            }
        }
        return false;
    }
    bool recursive(uint32_t function) const {
        return reaches(function, function);
    }
    static std::optional<uint32_t> fuel_amount(const std::string& text) {
        if (text.empty() || text.size() > 2 ||
            text.find_first_not_of("0123456789") != std::string::npos) {
            return std::nullopt;
        }
        auto value = static_cast<uint32_t>(std::stoul(text));
        return value <= 64 ? std::optional<uint32_t>(value) : std::nullopt;
    }
    void unfolding(NodeId id, Function& f) {
        bool fuel = false;
        for (auto attribute : c_.ast.children(node(id).attributes)) {
            auto attribute_name = name(node(attribute).name);
            if (attribute_name != "fuel" && attribute_name != "opaque") {
                continue;
            }
            if (f.mode != Mode::Specification) {
                unfolding_error(attribute,
                                "@" + attribute_name + " applies only to spec functions");
            }
            auto args = c_.ast.children(attribute);
            if (attribute_name == "opaque") {
                if (f.opaque || !args.empty()) {
                    unfolding_error(attribute, f.opaque ? "duplicate @opaque" : "use @opaque");
                }
                f.opaque = true;
                continue;
            }
            if (fuel) {
                unfolding_error(attribute, "duplicate @fuel");
            }
            fuel = true;
            fuel_attributes_[id.value] = attribute;
            auto text = args.size() == 1 && !node(args[0]).name &&
                                node(node(args[0]).operand()).kind == NodeKind::Integer
                            ? name(node(node(args[0]).operand()).name)
                            : std::string();
            auto amount = fuel_amount(text);
            if (!amount) {
                unfolding_error(attribute, "use @fuel(N) with N from 0 to 64");
            }
            f.fuel = *amount;
        }
        if (f.opaque && fuel) {
            unfolding_error(id, "@opaque and @fuel conflict; reveal an opaque specification "
                                "where its definition is needed");
        }
        if (f.opaque) {
            f.fuel = 0;
        }
    }
    void requirement(sem::FunctionId id) {
        const auto& f = c_.semantics.functions[id.value];
        const auto& protocol = c_.semantics.protocols[f.requirement.value];
        if (protocol.effect) {
            witness_error(c_.ast.children(node(f.syntax).contracts)[0],
                          "contracts on effect operations are not supported");
        }
        header(f.syntax, id, true);
        p_.functions.back().requirement = true;
    }
    // Each verified witness of a requirement with a contract inherits that contract, with
    // the protocol's Self read as the conforming type. Unverified witnesses stay unbound:
    // concrete uses of them are unsupported.
    void bind_witnesses() {
        std::vector<std::pair<uint32_t, uint32_t>> bindings;
        for (const auto& [_, table] : c_.semantics.conformances) {
            for (auto [requirement, implementation] : table) {
                bindings.emplace_back(requirement, implementation.value);
            }
        }
        for (uint32_t i = 1; i < c_.semantics.functions.size(); ++i) {
            if (auto body = c_.semantics.functions[i].default_implementation) {
                bindings.emplace_back(i, body.value);
            }
        }
        std::sort(bindings.begin(), bindings.end());
        bindings.erase(std::unique(bindings.begin(), bindings.end()), bindings.end());
        for (auto [requirement, implementation] : bindings) {
            auto source = p_.executables.find(requirement);
            auto target = p_.executables.find(implementation);
            if (source == p_.executables.end() || target == p_.executables.end()) {
                continue;
            }
            auto& witness = p_.functions[target->second.value];
            if (witness.inherits && witness.inherits != source->second) {
                try {
                    witness_error(witness.declaration,
                                  "this method implements both '" +
                                      p_.functions[witness.inherits.value].name + "' and '" +
                                      p_.functions[source->second.value].name +
                                      "', which have contracts; a witness inherits one contract");
                } catch (InvalidSpecification&) {
                }
                continue;
            }
            const auto& declared = c_.semantics.functions[requirement];
            witness.inherits = source->second;
            witness.self_parameter = std::get<sem::ParameterId>(
                c_.semantics.types[c_.semantics.protocols[declared.requirement.value].self].data);
            witness.self_type = c_.semantics.functions[implementation].owner;
            const auto& implemented = c_.semantics.functions[implementation];
            if (!implemented.default_owner && declared.declared_generics() > 1) {
                size_t owner =
                    implemented.owner ? c_.semantics.types[implemented.owner].arguments.size() : 0;
                for (size_t i = 1; i < declared.declared_generics() &&
                                   owner + i - 1 < implemented.declared_generics();
                     ++i) {
                    witness.inherited_generics.emplace_back(declared.generics[i],
                                                            implemented.generics[owner + i - 1]);
                }
            }
        }
    }
    void collect_closures() {
        std::map<uint32_t, uint32_t> closures;
        for (uint32_t i = 1; i < c_.semantics.functions.size(); ++i) {
            const auto& f = c_.semantics.functions[i];
            if (f.closure && f.syntax && !f.expansion_origin) {
                closures[f.syntax.value] = i;
            }
        }
        auto collect = [&](uint32_t function) {
            if (p_.executables.contains(function)) {
                return;
            }
            try {
                header(c_.semantics.functions[function].syntax, sem::FunctionId{function}, true);
            } catch (InvalidSpecification&) {
            }
        };
        for (const auto& [syntax, function] : closures) {
            if (node(NodeId{syntax}).contracts.count) {
                collect(function);
            }
        }
        for (uint32_t i = 1; i < p_.functions.size(); ++i) {
            if (!p_.functions[i].executable) {
                continue;
            }
            auto root = c_.semantics.functions[p_.functions[i].executable.value].syntax;
            std::vector<NodeId> pending;
            if (root && node(root).kind == NodeKind::Closure) {
                pending.push_back(node(root).body());
            } else if (root) {
                pending.push_back(root);
            }
            while (!pending.empty()) {
                auto id = pending.back();
                pending.pop_back();
                if (!id) {
                    continue;
                }
                if (node(id).kind == NodeKind::Closure) {
                    if (auto found = closures.find(id.value); found != closures.end()) {
                        collect(found->second);
                    }
                    continue;
                }
                c_.ast.for_each_child(id, [&](NodeId child) { pending.push_back(child); });
            }
        }
    }
    // A mutating closure changes its `var` captures, and its body may write the
    // environment. Callers through a CallMut bound rely on a contract over the stable
    // captures; one that reads a `var` capture is recorded and only serves direct calls.
    void closure_contract() {
        const auto& runtime = c_.semantics.functions[function().executable.value];
        if (!runtime.closure || runtime.closure_mode() != cfg::CallMode::Mutating) {
            return;
        }
        const auto fields = c_.semantics.types.record(runtime.parameters[0].type).fields;
        std::function<void(ExprId)> stable = [&](ExprId id) {
            const auto& e = p_.expressions[id.value];
            if (e.kind == ExprKind::Field && !e.arguments.empty()) {
                const auto& base = p_.expressions[e.arguments[0].value];
                if (base.kind == ExprKind::Local && base.index == 1 && e.index < fields.size() &&
                    fields[e.index].mutable_field) {
                    function().mutable_contract = true;
                }
            }
            for (auto argument : e.arguments) {
                stable(argument);
            }
        };
        for (auto clause : function().preconditions) {
            stable(clause);
        }
        for (auto clause : function().postconditions) {
            stable(clause);
        }
        if (function().modifies.empty()) {
            Expression self;
            self.kind = ExprKind::Local;
            self.type = native(runtime.parameters[0].type);
            self.index = 1;
            self.span = runtime.span;
            function().modifies.push_back(add(std::move(self)));
        }
    }
    [[noreturn]] void callable_error(NodeId id, std::string message) {
        c_.diagnostics.error("E0414", node(id).span, std::move(message));
        throw InvalidSpecification{};
    }
    void logical_generics(NodeId id, Function& f) {
        for (auto parameter : c_.ast.children(node(id).generics)) {
            const auto& syntax = node(parameter);
            auto spelling = name(syntax.name);
            if (syntax.marks & ValueParameter) {
                generic_error(parameter, "size parameters of logical functions are not "
                                         "supported yet");
            }
            auto bounds = c_.ast.children(syntax.annotation());
            if (type_parameters_.contains(spelling) || c_.semantics.types.named(spelling) ||
                spelling == "Self" || spelling == "MathInt" || spelling == "Seq") {
                generic_error(parameter, "logical type parameter '" + spelling +
                                             "' conflicts with a type or another parameter");
            }
            sem::GenericParameter generic;
            generic.syntax = parameter;
            generic.name = syntax.name;
            // Logical values are mathematical: never copied, moved or dropped at run time.
            generic.copyable = true;
            generic.bitwise_copyable = true;
            for (auto bound : bounds) {
                auto arguments = c_.ast.children(bound);
                if (name(node(bound).name) != "Call" || arguments.size() != 1 ||
                    name(node(arguments[0]).name) != "Function" || generic.callable) {
                    generic_error(
                        bound,
                        "logical type parameters accept an immutable Call signature or no bound");
                }
                auto signature_node = arguments[0];
                if (node(signature_node).effects() || node(signature_node).borrow_sources().count) {
                    generic_error(bound, "model predicates are pure and return value types");
                }
                sem::FunctionType signature;
                signature.result = native_type(annotation(node(signature_node).annotation()));
                if (!signature.result || signature.result == sem::builtin(mir::Builtin::Void)) {
                    generic_error(bound, "model predicate signatures require native value results");
                }
                for (auto input : c_.ast.children(signature_node)) {
                    if (node(input).kind == NodeKind::Parameter) {
                        generic_error(input,
                                      "model predicate inputs are positional immutable values");
                    }
                    auto type = native_type(annotation(input));
                    if (!type || type == sem::builtin(mir::Builtin::Void)) {
                        generic_error(input, "model predicate inputs require native value types");
                    }
                    signature.parameters.push_back(type);
                }
                sem::DynamicType callable;
                callable.protocol_name = "Call";
                callable.call_mode = cfg::CallMode::Read;
                callable.callable_signature = c_.semantics.types.function(std::move(signature));
                generic.callable = c_.semantics.types.dynamic(std::move(callable));
            }
            auto generic_id = c_.semantics.types.parameter(std::move(generic), spelling);
            f.generics.push_back(generic_id);
            type_parameters_[spelling] = c_.semantics.types.parameter(generic_id).type;
        }
        if (!f.generics.empty() && f.has_external_proof()) {
            c_.diagnostics.error(
                "E0404", f.external_proofs.empty() ? f.lean_span : f.external_proofs[0].span,
                f.external_proofs.empty() ? "a Lean-proved lemma cannot be generic yet"
                                          : "an externally proved lemma cannot be generic yet");
            throw InvalidSpecification{};
        }
    }
    void header(NodeId id, sem::FunctionId executable = {}, bool implicit = false,
                std::string suffix = {}) {
        type_parameters_.clear();
        Function f;
        f.declaration = id;
        f.span = node(id).span;
        f.executable = executable;
        f.name = executable ? c_.semantics.functions[executable.value].qualified_name
                            : qualified(name(node(id).name), id);
        f.name += suffix;
        if (executable && c_.semantics.functions[executable.value].default_owner) {
            f.name += "#default";
        }
        f.mode = node(id).modifiers & Specification ? Mode::Specification
                 : node(id).modifiers & Proof       ? Mode::Proof
                                                    : Mode::Executable;
        bool marked = selected(id, f.partial) || implicit;
        external_proof(id, f);
        unfolding(id, f);
        if (f.mode == Mode::Executable && !marked) {
            if (node(id).contracts.count) {
                fail(id, "executable contracts require @verify");
            }
            return;
        }
        if (f.mode != Mode::Executable) {
            if (f.partial || node(id).constraints.count || node(id).borrow_sources().count ||
                (node(id).modifiers & (Unsafe | Mutating | Static))) {
                fail(id, "logical functions require total, pure signatures without where "
                         "clauses");
            }
            logical_generics(id, f);
            for (auto parameter : c_.ast.children(id)) {
                if (node(parameter).modifiers & (Inout | Borrowing | Out)) {
                    fail(parameter, "logical parameters are immutable values");
                }
                span_parameter_ = true;
                auto type = annotation(node(parameter).annotation());
                span_parameter_ = false;
                f.parameters.push_back(
                    variable(name(node(parameter).name), type, node(parameter).span));
                f.labels.push_back(name(node(parameter).label));
                const auto& annotated = node(node(parameter).annotation());
                if (name(annotated.name) == "ReadSpan" && !(annotated.marks & Optional)) {
                    span_parameters_.insert(f.parameters.back().value);
                }
            }
            f.result = annotation(node(id).return_type());
            if (f.mode == Mode::Proof && f.result != void_type) {
                fail(id, "proof functions are lemmas and return Void");
            }
            if (!node(id).body() && !f.has_external_proof()) {
                fail(id, "logical functions require a checked body; axioms are not supported");
            }
            if (c_.semantics.names.contains(f.name)) {
                fail(id, "logical and executable declarations cannot share a name");
            }
        } else {
            const auto& runtime = c_.semantics.functions[executable.value];
            if (runtime.closure && node(id).contracts.count) {
                if (runtime.closure_mode() == cfg::CallMode::Consuming) {
                    callable_error(id, "contracts on consuming closures are not supported; "
                                       "CallOnce callables have no verification model yet");
                }
                if (!runtime.evidence.empty() || !runtime.captured_evidence.empty()) {
                    callable_error(id, "contracts on closures with effects are not supported");
                }
            }
            if (c_.semantics.functions[executable.value].async || (node(id).modifiers & Async)) {
                fail(id, "async functions cannot be verified; suspension has no proof model");
            }
            if (c_.semantics.functions[executable.value].yields() || (node(id).marks & Generator)) {
                fail(id, "generators and functions that use Yield<T> cannot be verified; "
                         "suspension has no proof model");
            }
            f.result = native(c_.semantics.functions[executable.value].result);
        }
        if (p_.names.contains(f.name)) {
            fail(id, "duplicate verification declaration");
        }
        FunctionId index{static_cast<uint32_t>(p_.functions.size())};
        p_.names.emplace(f.name, index);
        if (executable) {
            p_.executables.emplace(executable.value, index);
        }
        p_.functions.push_back(std::move(f));
    }
    // With all stored fields private, only the declaring type can break its invariant.
    void invariant_header(sem::TypeId type) {
        const auto& t = c_.semantics.types[type];
        if (t.kind != sem::TypeKind::Record || !t.declaration || t.definition ||
            node(t.declaration).kind != NodeKind::Struct) {
            return;
        }
        std::vector<NodeId> clauses;
        for (auto member : c_.ast.children(t.declaration)) {
            if (node(member).kind == NodeKind::Contract) {
                clauses.push_back(member);
            }
        }
        if (clauses.empty()) {
            return;
        }
        if (node(t.declaration).generics.count) {
            fail(clauses.front(), "type invariants on generic structs are not supported yet");
        }
        for (auto member : c_.ast.children(t.declaration)) {
            if (node(member).kind == NodeKind::Field && !(node(member).modifiers & Private)) {
                fail(member, "a type invariant requires private stored fields: code outside "
                             "the struct could construct or change a value that breaks it");
            }
        }
        Function f;
        f.declaration = t.declaration;
        f.span = node(clauses.front()).span;
        f.name = t.name + ".invariant";
        f.mode = Mode::Specification;
        f.invariant_of = type;
        f.parameters.push_back(variable("self", native(type), f.span));
        f.labels.push_back("_");
        f.result = bool_type;
        if (p_.names.contains(f.name) || c_.semantics.names.contains(f.name)) {
            fail(clauses.front(), "'" + f.name + "' is already declared");
        }
        FunctionId index{static_cast<uint32_t>(p_.functions.size())};
        p_.names.emplace(f.name, index);
        p_.invariants.emplace(type.value, index);
        p_.functions.push_back(std::move(f));
    }
    void check_function(FunctionId id) {
        function_ = id;
        // An invalid clause can abort the previous function midway through a label.
        asm_loop_ = nullptr;
        asm_registers_ = nullptr;
        scopes_ = {{}};
        triggers_.clear();
        marking_ = false;
        postcondition_ = false;
        logical_body_ = false;
        auto declaration = function().declaration;
        type_parameters_.clear();
        if (function().executable) {
            const auto& runtime = c_.semantics.functions[function().executable.value];
            for (auto parameter : runtime.generics) {
                const auto& generic = c_.semantics.types.parameter(parameter);
                if (!generic.size && generic.type) {
                    type_parameters_[generic.display_name] = generic.type;
                }
            }
            if (runtime.owner) {
                type_parameters_["Self"] = runtime.owner;
            }
            for (uint32_t i = 1; i <= runtime.parameters.size(); ++i) {
                Expression reference;
                reference.kind = ExprKind::Local;
                reference.type = native(runtime.parameters[i - 1].type);
                reference.index = i;
                reference.span = runtime.span;
                if (runtime.parameters[i - 1].name == "result") {
                    fail(declaration, "rename parameter 'result' to use contracts");
                }
                bind(runtime.parameters[i - 1].name, add(std::move(reference)), declaration);
            }
            if (runtime.closure && !runtime.thin_closure && !runtime.parameters.empty()) {
                Expression self;
                self.kind = ExprKind::Local;
                self.type = native(runtime.parameters[0].type);
                self.index = 1;
                self.span = runtime.span;
                auto environment = add(std::move(self));
                const auto fields = c_.semantics.types.record(runtime.parameters[0].type).fields;
                for (uint32_t i = 0; i < fields.size(); ++i) {
                    if (fields[i].name.starts_with("$")) {
                        continue;
                    }
                    Expression capture;
                    capture.kind = ExprKind::Field;
                    capture.type = native(fields[i].type);
                    capture.index = i;
                    capture.arguments = {environment};
                    capture.span = fields[i].span;
                    bind(fields[i].name, add(std::move(capture)), declaration);
                }
            }
            for (auto parameter : runtime.generics) {
                const auto& generic = c_.semantics.types.parameter(parameter);
                if (generic.size) {
                    Expression reference;
                    reference.kind = ExprKind::Size;
                    reference.type = native(c_.semantics.types.named("Int"));
                    reference.index = parameter.value;
                    reference.span = runtime.span;
                    bind(generic.display_name, add(std::move(reference)), declaration);
                }
            }
        } else {
            for (auto generic : function().generics) {
                const auto& parameter = c_.semantics.types.parameter(generic);
                type_parameters_[parameter.display_name] = parameter.type;
            }
            for (auto parameter : function().parameters) {
                Expression reference;
                reference.kind = ExprKind::Variable;
                reference.variable = parameter;
                reference.type = p_.variables[parameter.value].type;
                reference.span = p_.variables[parameter.value].span;
                bind(p_.variables[parameter.value].name, add(std::move(reference)), declaration);
            }
        }
        const bool inherited = bool(function().inherits);
        if (inherited && !function().name.ends_with("#default") &&
            node(declaration).contracts.count) {
            witness_error(c_.ast.children(node(declaration).contracts)[0],
                          "this method implements '" +
                              p_.functions[function().inherits.value].name +
                              "', whose contract it inherits; remove its own contract clauses");
        }
        for (auto clause :
             inherited ? std::span<const NodeId>{} : c_.ast.children(node(declaration).contracts)) {
            auto kind = name(node(clause).name);
            postcondition_ = kind == "ensures";
            if (function().mode == Mode::Specification && kind != "decreases") {
                fail(clause,
                     "spec definitions are total on every input; only decreases is permitted");
            }
            for (auto expr : c_.ast.children(clause)) {
                auto value = expression(expr, kind == "requires" || kind == "ensures" ? bool_type
                                                                                      : TypeId{});
                if (kind == "requires" || kind == "ensures") {
                    expect(value, bool_type, expr);
                    (kind == "requires" ? function().preconditions : function().postconditions)
                        .push_back(value);
                } else if (kind == "decreases") {
                    if (!integer(p_.expressions[value.value].type)) {
                        fail(expr, "decreasing measures require integers");
                    }
                    function().decreases.push_back(value);
                } else {
                    if (!function().executable) {
                        fail(expr, "logical functions cannot modify runtime storage");
                    }
                    auto root = value;
                    const auto& footprint = p_.expressions[value.value];
                    bool raw_range = footprint.kind == ExprKind::RawMemory &&
                                     footprint.index == static_cast<uint32_t>(RawPredicate::Bytes);
                    if (raw_range) {
                        root = footprint.arguments.front();
                        auto pointer = native_type(p_.expressions[root.value].type);
                        if (!c_.semantics.types.pointer(pointer).writable) {
                            fail(expr, "modifies raw_bytes requires a mutable pointer");
                        }
                    }
                    bool element = false;
                    while (p_.expressions[root.value].kind == ExprKind::Field ||
                           p_.expressions[root.value].kind == ExprKind::Index) {
                        const auto& step = p_.expressions[root.value];
                        if (step.kind == ExprKind::Index) {
                            auto array = native_type(p_.expressions[step.arguments[0].value].type);
                            if (!array || c_.semantics.types[array].kind != sem::TypeKind::Array) {
                                fail(expr, "a modifies element must be of a fixed array (name a "
                                           "span for its elements)");
                            }
                            element = true;
                        }
                        root = step.arguments.front();
                    }
                    const auto& access = p_.expressions[root.value];
                    const auto& runtime = c_.semantics.functions[function().executable.value];
                    if (access.kind != ExprKind::Local || !access.index ||
                        access.index > runtime.parameters.size()) {
                        fail(expr, "modifies requires an input root or field (name a span for its "
                                   "elements)");
                    }
                    const auto& parameter = runtime.parameters[access.index - 1];
                    auto& types = c_.semantics.types;
                    auto kind = types[parameter.type].kind;
                    bool view = kind == sem::TypeKind::Span
                                    ? types.span(parameter.type).writable
                                    : kind == sem::TypeKind::Reference &&
                                          types.pointer(parameter.type).writable;
                    if (element && kind != sem::TypeKind::Record && kind != sem::TypeKind::Array) {
                        fail(expr, "a modifies element must be within an inout record or array");
                    }
                    if (kind == sem::TypeKind::Record &&
                        types.record(parameter.type).column_view == 2) {
                        if (element) {
                            fail(expr, "modifies must name a writable column of the input view");
                        }
                        const auto& field = p_.expressions[value.value];
                        auto type = native_type(field.type);
                        if (field.kind != ExprKind::Field ||
                            p_.expressions[field.arguments[0].value].kind != ExprKind::Local ||
                            !type || types[type].kind != sem::TypeKind::Span ||
                            !types.span(type).writable) {
                            fail(expr, "modifies must name a writable column of the input view");
                        }
                        view = true;
                    }
                    if (!raw_range && parameter.convention != mir::Convention::Inout && !view) {
                        fail(expr, "modifies requires an inout input or mutable view");
                    }
                    function().modifies.push_back(value);
                }
            }
        }
        postcondition_ = false;
        if (function().executable) {
            closure_contract();
        }
        if (function().requirement) {
            return; // signature only: a default body is its own function
        }
        if (function().executable) {
            runtime_body(node(declaration).body());
        } else if (function().invariant_of) {
            logical_body_ = true;
            ExprId conjunction;
            for (auto member : c_.ast.children(declaration)) {
                if (node(member).kind != NodeKind::Contract) {
                    continue;
                }
                for (auto expr : c_.ast.children(member)) {
                    auto value = expression(expr, bool_type);
                    expect(value, bool_type, expr);
                    if (!conjunction) {
                        conjunction = value;
                        continue;
                    }
                    Expression both;
                    both.kind = ExprKind::Binary;
                    both.op = TokenKind::AndAnd;
                    both.type = bool_type;
                    both.span = node(expr).span;
                    both.arguments = {conjunction, value};
                    conjunction = add(std::move(both));
                }
            }
            Statement result;
            result.kind = StmtKind::Return;
            result.span = function().span;
            result.expression = conjunction;
            Statement block;
            block.kind = StmtKind::Block;
            block.span = function().span;
            block.children = {add(std::move(result))};
            function().body = add(std::move(block));
        } else {
            logical_body_ = true;
            if (!function().has_external_proof()) {
                function().body = statement(node(declaration).body());
            } else {
                Statement empty;
                empty.kind = StmtKind::Block;
                empty.span = function().lean_span;
                function().body = add(std::move(empty));
            }
        }
    }

#include "proof_models.inc"

    // Proofs have no abstract sort for an opaque result. Reject the boundary
    // before building obligations, including instantiations by unverified code.
    void check_opaque_boundaries() {
        auto& sem = c_.semantics;
        if (p_.executables.empty() ||
            std::none_of(sem.functions.begin(), sem.functions.end(),
                         [](const auto& f) { return bool(f.opaque_result); })) {
            return;
        }
        auto reject = [&](SourceSpan span) {
            c_.diagnostics.error("E0310", span,
                                 "verification of opaque results is not supported yet");
        };
        for (uint32_t i = 1; i < sem.functions.size(); ++i) {
            const auto& function = sem.functions[i];
            bool verified = p_.executables.contains(i);
            auto opaque = [&](const auto& value) { return sem.types.contains_opaque(value.type); };
            if (verified && (sem.types.contains_opaque(function.result) ||
                             std::any_of(function.locals.begin(), function.locals.end(), opaque))) {
                reject(function.span);
                continue;
            }
            for (auto call : function.calls) {
                const auto& info = sem.info[call.value];
                if ((verified || p_.executables.contains(info.target)) &&
                    (opaque(info) ||
                     std::any_of(info.arguments.begin(), info.arguments.end(), opaque))) {
                    reject(node(call).span);
                    break;
                }
            }
        }
    }

    // Staged bodies have no generic CFG. Reuse the instance cache for direct
    // calls in checked, non-generic bodies. Never recursively instantiate a
    // new call graph here. Unresolved dependencies still reach the template
    // and therefore cannot be discharged by a different specialization.
    void staged_roots() {
        auto& sem = c_.semantics;
        const auto count = p_.functions.size();
        for (size_t i = 1; i < count && c_.ok(); ++i) {
            auto caller = p_.functions[i].executable;
            if (!caller || !sem.functions[caller.value].generics.empty()) {
                continue;
            }
            const auto calls = sem.functions[caller.value].calls;
            for (auto call : calls) {
                const auto& info = sem.info[call.value];
                auto root = p_.executables.find(info.target);
                if (root == p_.executables.end() || info.resolution != sem::Resolution::Function) {
                    continue;
                }
                const auto& target = sem.functions[info.target];
                if (!target.staged || target.owner || target.reference_active ||
                    target.dependent_metadata || info.arguments.empty() ||
                    info.arguments.size() != target.generics.size() ||
                    std::ranges::any_of(info.arguments,
                                        [](auto a) { return a.type || a.size.parameter; })) {
                    continue;
                }
                check_cancelled(c_.options.cancel);
                // Expansion may reallocate both the syntax and semantic tables.
                auto arguments = info.arguments;
                std::string suffix = "<";
                for (size_t j = 0; j < arguments.size(); ++j) {
                    if (j) {
                        suffix += ",";
                    }
                    auto n = arguments[j].size.value;
                    suffix += sem.types.parameter(target.generics[j]).boolean
                                  ? (n ? "true" : "false")
                                  : std::to_string(n);
                }
                suffix += ">";
                auto instance = c_.collect_state->expand(sem::FunctionId{info.target}, arguments,
                                                         node(call).span);
                if (!c_.ok()) {
                    return;
                }
                p_.staged_calls.emplace(call.value, instance);
                if (!p_.executables.contains(instance.value)) {
                    header(sem.functions[instance.value].syntax, instance, true, suffix);
                    p_.staged_instances[root->second.value].push_back(
                        p_.executables.at(instance.value));
                }
            }
        }
    }

  public:
    explicit Collector(Compilation& c) : c_(c), p_(c.proofs) {}
    void run() {
        if (c_.ast.has_models) {
            collect_model_headers();
        }
        for (auto declaration : c_.active_declarations()) {
            if (node(declaration).kind == NodeKind::Function &&
                (node(declaration).modifiers & (Specification | Proof))) {
                try {
                    header(declaration);
                } catch (InvalidSpecification&) {
                }
            }
        }
        for (uint32_t t = 1; t < c_.semantics.types.size(); ++t) {
            try {
                invariant_header(sem::TypeId{t});
            } catch (InvalidSpecification&) {
            }
        }
        for (uint32_t i = 1; i < c_.semantics.functions.size(); ++i) {
            const auto& f = c_.semantics.functions[i];
            const bool contract = f.syntax && node(f.syntax).contracts.count;
            if (f.requirement) {
                if (contract) {
                    try {
                        requirement(sem::FunctionId{i});
                    } catch (InvalidSpecification&) {
                    }
                }
                continue;
            }
            if (!f.syntax || f.global_initializer() || f.closure || f.expansion_origin ||
                f.primitive != sem::Primitive::None) {
                continue;
            }
            try {
                // A default shares its requirement's syntax: verified when that has a contract.
                header(f.syntax, sem::FunctionId{i},
                       (f.default_owner && contract) ||
                           model_executables_.contains(f.qualified_name));
            } catch (InvalidSpecification&) {
            }
        }
        if (!c_.ok()) {
            return;
        }
        try {
            staged_roots();
        } catch (InvalidSpecification&) {
            return;
        }
        if (!c_.ok()) {
            return;
        }
        collect_closures();
        bind_witnesses();
        auto before_opaque = c_.diagnostics.error_count();
        check_opaque_boundaries();
        if (c_.diagnostics.error_count() != before_opaque) {
            return;
        }
        for (uint32_t i = 1; i < p_.functions.size() && !c_.diagnostics.full(); ++i) {
            if (generated_models_.contains(i)) {
                continue;
            }
            try {
                check_function(FunctionId{i});
            } catch (InvalidSpecification&) {
            }
        }
        if (c_.models && c_.ok()) {
            collect_model_operations();
            collect_model_bindings();
        }
        for (auto& f : p_.functions) {
            if (f.inherits) {
                const auto& source = p_.functions[f.inherits.value];
                f.preconditions = source.preconditions;
                f.postconditions = source.postconditions;
                f.modifies = source.modifies;
            }
        }
        // Each recursive call of a generic function passes the caller's own parameters, so
        // the instances a definition needs stay finite.
        for (const auto& call : generic_calls_) {
            if (c_.diagnostics.full() || !reaches(call.callee, call.caller)) {
                continue;
            }
            const auto& caller = p_.functions[call.caller].generics;
            for (auto argument : call.arguments) {
                const auto& t = c_.semantics.types[argument];
                bool own = t.kind == sem::TypeKind::Parameter &&
                           std::find(caller.begin(), caller.end(),
                                     std::get<sem::ParameterId>(t.data)) != caller.end();
                if (!own) {
                    c_.diagnostics.error(
                        "E0412", node(call.site).span,
                        "polymorphic recursion: '" + p_.functions[call.callee].name +
                            "' is called at '" + t.name +
                            "' within its own recursion; recursive calls must pass the "
                            "caller's type parameters unchanged");
                    break;
                }
            }
        }
        // Fuel bounds the unfolding of recursive definitions; elsewhere it means nothing.
        for (uint32_t i = 1; i < p_.functions.size() && !c_.diagnostics.full(); ++i) {
            auto attribute = fuel_attributes_.find(p_.functions[i].declaration.value);
            if (attribute != fuel_attributes_.end() && !recursive(i)) {
                c_.diagnostics.error("E0411", node(attribute->second).span,
                                     "@fuel applies only to recursive spec functions; use "
                                     "@opaque to hide a definition");
            }
        }
        for (uint32_t i = 1; i < c_.ast.size() && !c_.diagnostics.full(); ++i) {
            const auto& syntax = node(NodeId{i});
            if (syntax.kind != NodeKind::ProofBlock && !(syntax.modifiers & Ghost) &&
                !((syntax.kind == NodeKind::While || syntax.kind == NodeKind::For) &&
                  syntax.contracts.count)) {
                continue;
            }
            bool deferred = std::any_of(
                deferred_regions_.begin(), deferred_regions_.end(), [&](SourceSpan region) {
                    return region.file == syntax.span.file && region.begin <= syntax.span.begin &&
                           region.end >= syntax.span.end;
                });
            if (!deferred && !checked_ghost_.contains(i) &&
                !c_.selection.is_inactive(syntax.span)) {
                try {
                    fail(NodeId{i}, "proof annotations require a checked verification body; "
                                    "closure bodies are not supported");
                } catch (InvalidSpecification&) {
                }
            }
        }
    }
};
} // namespace
void collect(Compilation& compilation) {
    if (compilation.ast.has_verification) {
        Collector(compilation).run();
    }
}
} // namespace yugo::proof
