#include "internal.h"
#include "yugo/models.h"
#include "yugo/proof.h"

#include <algorithm>
#include <functional>
#include <set>
#include <tuple>

namespace yugo::ide {
namespace {
bool nominal(NodeKind kind) {
    return kind == NodeKind::Struct || kind == NodeKind::Enum || kind == NodeKind::Protocol;
}
NodeId member_named(const Compilation& c, NodeId declaration, NodeKind kind,
                    std::string_view name) {
    if (!declaration) {
        return {};
    }
    for (auto member : c.ast.children(declaration)) {
        if (c.ast[member].kind == kind && c.atoms.get(c.ast[member].name) == name) {
            return member;
        }
    }
    return {};
}
NodeId declaration_of(const Compilation& c, sem::TypeId type) {
    if (!type || type.value >= c.semantics.types.size()) {
        return {};
    }
    // References and owners are transparent for member lookups.
    for (unsigned depth = 0; depth < 8; ++depth) {
        const auto& metadata = c.semantics.types[type];
        if (metadata.kind == sem::TypeKind::Reference || metadata.kind == sem::TypeKind::Pointer) {
            type = c.semantics.types.pointer(type).element;
        } else if (metadata.kind == sem::TypeKind::Owner && c.semantics.types.owner(type).element) {
            type = c.semantics.types.owner(type).element;
        } else {
            break;
        }
        if (!type) {
            return {};
        }
    }
    if (auto definition = c.semantics.types[type].definition) {
        type = definition;
    }
    auto declaration = c.semantics.types[type].declaration;
    if (!declaration || !nominal(c.ast[declaration].kind)) {
        return {};
    }
    return declaration;
}
bool builtin_type(const Compilation& c, std::string_view name) {
    static const std::set<std::string_view> names = {
        "Allocator",
        "Arena",
        "AtomicStorage",
        "AtomicInteger",
        "IntegerBits",
        "FloatingBits",
        "AtomicValue",
        "BitwiseCopyable",
        "ZeroValid",
        "AnyBitsValid",
        "Call",
        "CallMut",
        "CallOnce",
        "Copyable",
        "Kutu",
        "KutuReadGuard",
        "KutuWriteGuard",
        "Local",
        "Manual",
        "MathInt",
        "Movable",
        "Mutex",
        "MutexGuard",
        "MutRef",
        "Optional",
        "Owned",
        "ReadSpan",
        "Ref",
        "Result",
        "ScopedThread",
        "GpuPending",
        "Send",
        "Shared",
        "AtomicShared",
        "AtomicWeak",
        "Sized",
        "Storage",
        "Sync",
        "Thread",
        "Uninit",
        "Unique",
        "UnsafeCell",
        "UnsafeMutablePointer",
        "CVolatilePointer",
        "CVolatileMutablePointer",
        "UnsafePointer",
        "Weak",
        "WriteSpan",
        "Int",
        "UInt",
        "isize",
        "usize",
    };
    if (names.contains(name) || sem::reflection_marker(name).read) {
        return true;
    }
    auto scalar = c.semantics.types.named(name);
    return scalar && scalar.value < mir::builtin_count;
}
SymbolKind kind_of_declaration(const Compilation& c, NodeId declaration, NodeId parent) {
    switch (c.ast[declaration].kind) {
    case NodeKind::Struct:
    case NodeKind::Enum:
    case NodeKind::SpecModel:
    case NodeKind::SpecRefinement:
        return SymbolKind::Type;
    case NodeKind::Protocol:
        return SymbolKind::Protocol;
    case NodeKind::Function:
    case NodeKind::ModelOperation:
    case NodeKind::ModelPredicate:
        return parent && (nominal(c.ast[parent].kind) || c.ast[parent].kind == NodeKind::Extension)
                   ? SymbolKind::Method
                   : SymbolKind::Function;
    case NodeKind::Global:
        return SymbolKind::Global;
    case NodeKind::Constant:
        return SymbolKind::Constant;
    case NodeKind::Field:
        return SymbolKind::Field;
    case NodeKind::EnumCase:
        return SymbolKind::Case;
    case NodeKind::GenericParameter:
        return SymbolKind::GenericParameter;
    case NodeKind::AssociatedType:
        return SymbolKind::AssociatedType;
    case NodeKind::AssociatedBinding:
        return SymbolKind::TypeAlias;
    case NodeKind::Import:
        return SymbolKind::Module;
    case NodeKind::AttributeDeclaration:
        return SymbolKind::Attribute;
    case NodeKind::Capture:
        return SymbolKind::Capture;
    case NodeKind::Parameter:
        return SymbolKind::Parameter;
    default:
        return SymbolKind::Local;
    }
}
} // namespace

SymbolKind declaration_kind(const Compilation& c, NodeId declaration, NodeId parent) {
    return kind_of_declaration(c, declaration, parent);
}

std::optional<Symbol> Snapshot::lookup(std::string_view spelling, NodeId where) const {
    const auto& c = *compilation_;
    if (spelling.empty() || !where) {
        return std::nullopt;
    }
    auto file = c.ast[where].span.file;
    if (!file || file.value >= c.file_scopes.size()) {
        return std::nullopt;
    }
    auto separator = spelling.find('.');
    if (separator == std::string_view::npos) {
        for (auto current = where; current; current = parent(current)) {
            if (c.ast[current].kind == NodeKind::Extension) {
                auto extended = c.semantics.extensions.find(current.value);
                if (extended == c.semantics.extensions.end()) {
                    continue;
                }
                current = extended->second;
            }
            const auto& node = c.ast[current];
            for (auto generic : c.ast.children(node.generics)) {
                if (c.ast[generic].kind == NodeKind::GenericParameter &&
                    c.atoms.get(c.ast[generic].name) == spelling) {
                    return Symbol{SymbolKind::GenericParameter, generic};
                }
            }
            if (spelling == "Self" && nominal(node.kind)) {
                return Symbol{node.kind == NodeKind::Protocol ? SymbolKind::Protocol
                                                              : SymbolKind::Type,
                              current};
            }
            if (nominal(node.kind)) {
                for (auto member : c.ast.children(current)) {
                    auto kind = c.ast[member].kind;
                    if ((kind == NodeKind::AssociatedType || kind == NodeKind::AssociatedBinding) &&
                        c.atoms.get(c.ast[member].name) == spelling) {
                        return Symbol{SymbolKind::AssociatedType, member};
                    }
                }
            }
        }
        for (const auto& import : c.file_scopes[file.value].imports) {
            if (c.atoms.get(import.qualifier) == spelling) {
                return Symbol{SymbolKind::Module, import.syntax};
            }
        }
    }
    const auto& scope = c.file_scopes[file.value];
    const auto& module = c.source_modules[scope.module.value].name;
    std::vector<std::string> keys;
    std::vector<NodeId> enclosing;
    for (auto current = where; current; current = parent(current)) {
        auto kind = c.ast[current].kind;
        if (kind == NodeKind::Struct || kind == NodeKind::Enum) {
            enclosing.push_back(current);
        }
    }
    std::string path = module;
    std::vector<std::string> prefixes;
    for (auto it = enclosing.rbegin(); it != enclosing.rend(); ++it) {
        path += "." + std::string(c.atoms.get(c.ast[*it].name));
        prefixes.push_back(path);
    }
    for (auto it = prefixes.rbegin(); it != prefixes.rend(); ++it) {
        keys.push_back(*it + "." + std::string(spelling));
    }
    if (separator == std::string_view::npos) {
        keys.push_back(module + "." + std::string(spelling));
    } else {
        bool imported = false;
        for (const auto& import : scope.imports) {
            if (c.atoms.get(import.qualifier) == spelling.substr(0, separator)) {
                keys.push_back(c.source_modules[import.target.value].name +
                               std::string(spelling.substr(separator)));
                imported = true;
            }
        }
        if (!imported) {
            keys.push_back(module + "." + std::string(spelling));
        }
    }
    if (!index_->named) {
        index_->named = true;
        auto& names = index_->declarations;
        const auto& semantics = c.semantics;
        for (uint32_t i = 1; i < semantics.types.size(); ++i) {
            const auto& type = semantics.types[sem::TypeId{i}];
            if (type.declaration && !type.definition && nominal(c.ast[type.declaration].kind)) {
                names.emplace(type.name, type.declaration);
            }
        }
        for (uint32_t i = 1; i < semantics.protocols.size(); ++i) {
            names.emplace(semantics.protocols[i].name, semantics.protocols[i].syntax);
        }
        for (const auto& [name, function] : semantics.names) {
            names.emplace(name, semantics.functions[function.value].syntax);
        }
        for (const auto& [name, global] : semantics.global_names) {
            if (global.value < semantics.global_declarations.size()) {
                names.emplace(name, semantics.global_declarations[global.value]);
            }
        }
        for (const auto& [name, declaration] : c.metaprogramming.declarations) {
            names.emplace(name, declaration.syntax);
        }
        for (const auto& [name, alias] : semantics.aliases) {
            names.emplace(name, alias);
        }
        if (c.models) {
            for (const auto& model : c.models->models) {
                if (model.declaration) {
                    names.emplace(model.name, model.declaration);
                    for (auto predicate : model.predicates) {
                        const auto& definition = c.proofs.functions[predicate.value];
                        names.emplace(definition.name, definition.declaration);
                    }
                    for (auto operation : model.operations) {
                        const auto& op = c.models->operations[operation.value];
                        names.emplace(model.name + "." + op.name, op.declaration);
                    }
                }
            }
            for (const auto& refinement : c.models->refinements) {
                if (refinement.declaration) {
                    names.emplace(refinement.name, refinement.declaration);
                }
            }
        }
        for (auto declaration : c.active_declarations()) {
            const auto& node = c.ast[declaration];
            // Specification and proof functions are checked apart from sem.names.
            if ((node.kind == NodeKind::AttributeDeclaration || node.kind == NodeKind::Function) &&
                node.span.file && node.span.file.value < c.file_scopes.size()) {
                auto module = c.file_scopes[node.span.file.value].module;
                names.emplace(c.source_modules[module.value].name + "." +
                                  std::string(c.atoms.get(node.name)),
                              declaration);
            }
        }
    }
    for (const auto& key : keys) {
        auto found = index_->declarations.find(key);
        if (found != index_->declarations.end() && found->second) {
            return Symbol{kind_of_declaration(c, found->second, parent(found->second)),
                          found->second};
        }
    }
    return std::nullopt;
}

// Choose the lowest binding NodeId: parsed declarations precede synthesized nodes,
// and unordered-map iteration must not decide the source location.
std::optional<Symbol> Snapshot::local_symbol(sem::FunctionId function, uint32_t local) const {
    const auto& c = *compilation_;
    if (!function || function.value >= c.semantics.functions.size()) {
        return std::nullopt;
    }
    const auto& owner = c.semantics.functions[function.value];
    NodeId declaration;
    for (auto [syntax, index] : owner.bindings) {
        if (index != local) {
            continue;
        }
        NodeId candidate{syntax};
        const auto& node = c.ast[candidate];
        // `self` is bound by the function itself and has no declaring token.
        if (node.kind == NodeKind::Function || node.kind == NodeKind::Deinit) {
            return std::nullopt;
        }
        if (node.kind == NodeKind::For && node.loop_pattern()) {
            continue;
        }
        if (!declaration || candidate.value < declaration.value) {
            declaration = candidate;
        }
    }
    if (!declaration) {
        return std::nullopt;
    }
    return Symbol{c.ast[declaration].kind == NodeKind::Parameter ? SymbolKind::Parameter
                                                                 : SymbolKind::Local,
                  declaration};
}

std::optional<SourceSpan> Snapshot::operator_token(NodeId id) const {
    const auto& c = *compilation_;
    const auto& node = c.ast[id];
    if (!node.span.file || id.value >= c.semantics.info.size()) {
        return std::nullopt;
    }
    auto resolution = c.semantics.info[id.value].resolution;
    if (resolution != sem::Resolution::Operator && resolution != sem::Resolution::Subscript &&
        resolution != sem::Resolution::CommutedOperator &&
        resolution != sem::Resolution::SubscriptSet) {
        return std::nullopt;
    }
    uint32_t begin = node.span.begin, end = node.span.end;
    TokenKind wanted = node.op;
    if (node.kind == NodeKind::Binary || node.kind == NodeKind::Assign) {
        begin = extent(node.lhs()).end;
        end = c.ast[node.rhs()].span.begin;
    } else if (node.kind == NodeKind::Index) {
        begin = extent(node.base()).end;
        wanted = TokenKind::LBracket;
    }
    for (const auto& token : tokens(node.span.file)) {
        if (token.span.begin >= end) {
            break;
        }
        if (token.span.begin >= begin && token.kind == wanted) {
            return token.span;
        }
    }
    return std::nullopt;
}

std::optional<Symbol> Snapshot::operator_symbol(NodeId id) const {
    const auto& c = *compilation_;
    if (id.value >= c.semantics.info.size()) {
        return std::nullopt;
    }
    const auto& info = c.semantics.info[id.value];
    if ((info.resolution != sem::Resolution::Operator &&
         info.resolution != sem::Resolution::Subscript &&
         info.resolution != sem::Resolution::CommutedOperator &&
         info.resolution != sem::Resolution::SubscriptSet &&
         !(info.resolution == sem::Resolution::Slice && info.target)) ||
        !info.target || info.target >= c.semantics.functions.size()) {
        return std::nullopt;
    }
    auto target = sem::FunctionId{info.target};
    if (!info.arguments.empty() && info.arguments[0].type) {
        if (auto witness = c.semantics.witness(info.arguments[0].type, target)) {
            target = witness;
        }
    }
    auto syntax = c.semantics.functions[target.value].syntax;
    if (!syntax || c.ast[syntax].kind != NodeKind::Function) {
        return std::nullopt;
    }
    return Symbol{kind_of_declaration(c, syntax, parent(syntax)), syntax};
}

std::optional<Symbol> Snapshot::symbol_of(NodeId id) const {
    const auto& c = *compilation_;
    if (!id || id.value >= c.ast.size()) {
        return std::nullopt;
    }
    const auto& node = c.ast[id];
    auto up = parent(id);
    if (c.models) {
        auto found = c.models->references.find(id.value);
        if (found != c.models->references.end()) {
            return Symbol{kind_of_declaration(c, found->second, parent(found->second)),
                          found->second};
        }
    }
    if (auto found = c.semantics.constant_projections.find(id.value);
        found != c.semantics.constant_projections.end()) {
        return Symbol{SymbolKind::Constant, found->second.declaration};
    }
    switch (node.kind) {
    case NodeKind::Function:
    case NodeKind::SpecModel:
    case NodeKind::SpecRefinement:
    case NodeKind::ModelOperation:
    case NodeKind::ModelPredicate:
    case NodeKind::Struct:
    case NodeKind::Enum:
    case NodeKind::Protocol:
    case NodeKind::Field:
    case NodeKind::EnumCase:
    case NodeKind::GenericParameter:
    case NodeKind::AssociatedType:
    case NodeKind::AssociatedBinding:
    case NodeKind::Global:
    case NodeKind::Import:
    case NodeKind::AttributeDeclaration:
        return Symbol{kind_of_declaration(c, id, up), id};
    case NodeKind::Capture:
        if (c.semantics.evidence.contains(id.value)) {
            return node.name ? lookup(c.atoms.get(node.name), id) : std::nullopt;
        }
        return Symbol{kind_of_declaration(c, id, up), id};
    case NodeKind::Constant:
        return Symbol{
            up && c.ast[up].kind == NodeKind::Block ? SymbolKind::Local : SymbolKind::Constant, id};
    case NodeKind::Parameter: {
        auto owner = up ? c.ast[up].kind : NodeKind::Error;
        if (owner == NodeKind::Function || owner == NodeKind::ModelOperation ||
            owner == NodeKind::ModelState || owner == NodeKind::Closure ||
            owner == NodeKind::AttributeDeclaration || owner == NodeKind::Quantifier) {
            return Symbol{owner == NodeKind::Quantifier ? SymbolKind::Local : SymbolKind::Parameter,
                          id};
        }
        return std::nullopt;
    }
    case NodeKind::Binding:
        return node.name ? std::optional(Symbol{SymbolKind::Local, id}) : std::nullopt;
    case NodeKind::Pattern:
    case NodeKind::PatternBinding:
        return node.name ? std::optional(Symbol{SymbolKind::Local, id}) : std::nullopt;
    case NodeKind::For:
        return node.name && !node.loop_pattern() ? std::optional(Symbol{SymbolKind::Local, id})
                                                 : std::nullopt;
    case NodeKind::Name:
    case NodeKind::Member:
        return reference(id);
    case NodeKind::Binary:
    case NodeKind::Unary:
    case NodeKind::Assign:
    case NodeKind::Index:
        return operator_symbol(id);
    case NodeKind::Break:
    case NodeKind::Continue:
        for (auto loop = up; node.name && loop; loop = parent(loop)) {
            const auto& outer = c.ast[loop];
            if ((outer.kind == NodeKind::While || outer.kind == NodeKind::For) &&
                outer.label == node.name) {
                return Symbol{SymbolKind::Label, loop};
            }
            if (outer.kind == NodeKind::Function || outer.kind == NodeKind::Closure) {
                break;
            }
        }
        return std::nullopt;
    case NodeKind::Type:
        // Associated projections (TypeMember) are not resolved yet.
        return node.name ? lookup(c.atoms.get(node.name), id) : std::nullopt;
    case NodeKind::Argument:
        return label(id);
    case NodeKind::Attribute:
        return lookup(c.atoms.get(node.name), id);
    case NodeKind::PatternField: {
        if (!node.name || !up || up.value >= c.semantics.info.size()) {
            return std::nullopt;
        }
        const auto& info = c.semantics.info[up.value];
        auto declaration = declaration_of(c, info.type);
        if (info.type && c.semantics.types[info.type].kind == sem::TypeKind::Enum) {
            auto variant =
                member_named(c, declaration, NodeKind::EnumCase, c.atoms.get(c.ast[up].name));
            auto field = member_named(c, variant, NodeKind::Field, c.atoms.get(node.name));
            return field ? std::optional(Symbol{SymbolKind::Field, field}) : std::nullopt;
        }
        auto field = member_named(c, declaration, NodeKind::Field, c.atoms.get(node.name));
        return field ? std::optional(Symbol{SymbolKind::Field, field}) : std::nullopt;
    }
    case NodeKind::PatternConstructor: {
        if (!node.name) {
            return std::nullopt;
        }
        const auto& info =
            c.semantics.info.size() > id.value ? c.semantics.info[id.value] : sem::NodeInfo{};
        auto declaration = declaration_of(c, info.type);
        if (info.type && c.semantics.types[info.type].kind == sem::TypeKind::Record) {
            return declaration ? std::optional(Symbol{SymbolKind::Type, declaration})
                               : std::nullopt;
        }
        auto found = member_named(c, declaration, NodeKind::EnumCase, c.atoms.get(node.name));
        return found ? std::optional(Symbol{SymbolKind::Case, found}) : std::nullopt;
    }
    default:
        return std::nullopt;
    }
}

std::optional<Symbol> Snapshot::reference(NodeId id) const {
    const auto& c = *compilation_;
    const auto& node = c.ast[id];
    if (!node.name) {
        return std::nullopt;
    }
    auto name = c.atoms.get(node.name);
    sem::NodeInfo info;
    if (id.value < c.semantics.info.size()) {
        info = c.semantics.info[id.value];
    }
    const auto& semantics = c.semantics;
    switch (info.resolution) {
    case sem::Resolution::Local:
        return local_symbol(function_of(id), info.target);
    case sem::Resolution::Capture: {
        auto function = function_of(id);
        if (!function) {
            return std::nullopt;
        }
        const auto& owner = semantics.functions[function.value];
        auto closure = owner.inline_handler ? owner.inline_handler : owner.syntax;
        for (auto capture : c.ast.children(c.ast[closure].captures())) {
            if (c.ast[capture].name == node.name && !semantics.evidence.contains(capture.value)) {
                return Symbol{SymbolKind::Capture, capture};
            }
        }
        return std::nullopt;
    }
    case sem::Resolution::Global:
        if (info.target < semantics.global_declarations.size()) {
            return Symbol{SymbolKind::Global, semantics.global_declarations[info.target]};
        }
        return std::nullopt;
    case sem::Resolution::Field: {
        auto receiver = node.kind == NodeKind::Member ? node.base()
                        : node.kind == NodeKind::Name ? info.receiver
                                                      : NodeId{};
        if (!receiver || receiver.value >= semantics.info.size()) {
            return std::nullopt;
        }
        auto declaration = declaration_of(c, semantics.info[receiver.value].type);
        auto field = member_named(c, declaration, NodeKind::Field, name);
        return field ? std::optional(Symbol{SymbolKind::Field, field}) : std::nullopt;
    }
    case sem::Resolution::Lane:
    case sem::Resolution::Swizzle: {
        if (node.kind != NodeKind::Member || !node.base() ||
            node.base().value >= semantics.info.size()) {
            return std::nullopt;
        }
        auto declaration = declaration_of(c, semantics.info[node.base().value].type);
        auto field = member_named(c, declaration, NodeKind::Field, "lanes");
        return field ? std::optional(Symbol{SymbolKind::Field, field}) : std::nullopt;
    }
    case sem::Resolution::Variant: {
        auto declaration = declaration_of(c, info.type);
        auto found = member_named(c, declaration, NodeKind::EnumCase, name);
        return found ? std::optional(Symbol{SymbolKind::Case, found}) : std::nullopt;
    }
    case sem::Resolution::FunctionValue:
        if (info.target && info.target < semantics.functions.size()) {
            auto syntax = semantics.functions[info.target].syntax;
            return Symbol{kind_of_declaration(c, syntax, parent(syntax)), syntax};
        }
        return std::nullopt;
    default:
        break;
    }
    auto up = parent(id);
    if (up && c.ast[up].kind == NodeKind::Call && c.ast[up].callee() == id &&
        up.value < semantics.info.size()) {
        const auto& call = semantics.info[up.value];
        switch (call.resolution) {
        case sem::Resolution::Function:
        case sem::Resolution::Primitive:
        case sem::Resolution::DynamicCall:
            if (call.target && call.target < semantics.functions.size()) {
                auto syntax = semantics.functions[call.target].syntax;
                if (syntax && c.ast[syntax].kind == NodeKind::Function) {
                    return Symbol{kind_of_declaration(c, syntax, parent(syntax)), syntax};
                }
            }
            break;
        case sem::Resolution::Constructor:
            if (auto declaration = declaration_of(c, call.type)) {
                return Symbol{SymbolKind::Type, declaration};
            }
            break;
        case sem::Resolution::Variant: {
            auto found = member_named(c, declaration_of(c, call.type), NodeKind::EnumCase, name);
            if (found) {
                return Symbol{SymbolKind::Case, found};
            }
            break;
        }
        default:
            break;
        }
    }
    if (up && node.kind == NodeKind::Name) {
        auto owner = c.ast[up].kind == NodeKind::BorrowComponent ? parent(up) : up;
        auto owner_kind = owner ? c.ast[owner].kind : NodeKind::Error;
        const auto dependencies = c.ast.children(c.ast[up].borrow_sources());
        if ((owner_kind == NodeKind::Function || owner_kind == NodeKind::Closure) &&
            std::find(dependencies.begin(), dependencies.end(), id) != dependencies.end()) {
            for (auto parameter : c.ast.children(owner)) {
                if (c.ast[parameter].kind == NodeKind::Parameter &&
                    c.ast[parameter].name == node.name) {
                    return Symbol{SymbolKind::Parameter, parameter};
                }
            }
        }
    }
    if (node.kind == NodeKind::Name) {
        if (auto found = lookup(name, id)) {
            return found;
        }
        return scoped(id);
    }
    if (node.kind == NodeKind::Member && node.base() && c.ast[node.base()].kind == NodeKind::Name) {
        auto qualified =
            std::string(c.atoms.get(c.ast[node.base()].name)) + "." + std::string(name);
        if (auto found = lookup(qualified, id)) {
            return found;
        }
        if (auto owner = lookup(c.atoms.get(c.ast[node.base()].name), node.base());
            owner && owner->kind == SymbolKind::Type) {
            if (auto found = member_named(c, owner->declaration, NodeKind::EnumCase, name)) {
                return Symbol{SymbolKind::Case, found};
            }
            if (auto found = member_named(c, owner->declaration, NodeKind::Function, name)) {
                return Symbol{SymbolKind::Method, found};
            }
        }
    }
    return std::nullopt;
}

std::optional<Symbol> Snapshot::label(NodeId argument) const {
    const auto& c = *compilation_;
    const auto& node = c.ast[argument];
    auto call = parent(argument);
    if (!node.name || !call || c.ast[call].kind != NodeKind::Call ||
        call.value >= c.semantics.info.size()) {
        return std::nullopt;
    }
    auto name = c.atoms.get(node.name);
    const auto& info = c.semantics.info[call.value];
    if (info.resolution == sem::Resolution::Constructor) {
        auto field = member_named(c, declaration_of(c, info.type), NodeKind::Field, name);
        return field ? std::optional(Symbol{SymbolKind::Field, field}) : std::nullopt;
    }
    if (info.resolution == sem::Resolution::Variant && info.type) {
        const auto& variants = compilation_->semantics.types.enumeration(info.type).variants;
        if (info.target < variants.size()) {
            auto variant = member_named(c, declaration_of(c, info.type), NodeKind::EnumCase,
                                        variants[info.target].name);
            auto field = member_named(c, variant, NodeKind::Field, name);
            return field ? std::optional(Symbol{SymbolKind::Field, field}) : std::nullopt;
        }
    }
    if (auto callee = reference(c.ast[call].callee());
        callee && (callee->kind == SymbolKind::Function || callee->kind == SymbolKind::Method)) {
        for (auto parameter : c.ast.children(callee->declaration)) {
            if (c.ast[parameter].kind == NodeKind::Parameter &&
                c.atoms.get(c.ast[parameter].label) == name) {
                return Symbol{SymbolKind::Parameter, parameter};
            }
        }
    }
    return std::nullopt;
}

std::optional<Occurrence> Snapshot::occurrence_at(FileId file, uint32_t offset) const {
    auto path = path_at(file, offset);
    for (auto it = path.rbegin(); it != path.rend(); ++it) {
        const auto& node = compilation_->ast[*it];
        // The implicit RHS has a smaller extent than `let x`. Both occupy the
        // same name token, whose selected symbol is the new binding.
        if (node.kind == NodeKind::PatternTest && node.op == TokenKind::Let) {
            auto bindings = compilation_->ast.children(node.lhs());
            if (!bindings.empty()) {
                for (const auto& occurrence : occurrences(bindings.front())) {
                    if (occurrence.span.begin <= offset && offset <= occurrence.span.end) {
                        return occurrence;
                    }
                }
            }
        }
        for (const auto& occurrence : occurrences(*it)) {
            // At a shorthand name select the declaration, not its implicit source.
            if (occurrence.span.begin <= offset && offset <= occurrence.span.end &&
                !(occurrence.shorthand && !occurrence.declaration)) {
                return occurrence;
            }
        }
    }
    return std::nullopt;
}

std::vector<Occurrence> Snapshot::occurrences(NodeId id) const {
    const auto& c = *compilation_;
    std::vector<Occurrence> result;
    const auto& node = c.ast[id];
    if ((node.kind == NodeKind::While || node.kind == NodeKind::For) && node.label &&
        node.span.file) {
        result.push_back({id, label_span(id), Symbol{SymbolKind::Label, id}, true});
    }
    std::optional<SourceSpan> span;
    if (node.kind == NodeKind::Name && node.name) {
        span = SourceSpan{node.span.file, node.span.begin,
                          node.span.begin + static_cast<uint32_t>(c.atoms.get(node.name).size())};
    } else {
        span = name_span(id);
    }
    if (span && node.kind == NodeKind::Import) {
        if (node.label) {
            const auto& source = c.sources.file(node.span.file).text;
            auto label = c.atoms.get(node.label);
            auto at = span->end;
            auto blanks = [&] {
                while (at < source.size() && (source[at] == ' ' || source[at] == '\t')) {
                    ++at;
                }
            };
            blanks();
            if (source.compare(at, 2, "as") == 0) {
                at += 2;
                blanks();
                if (source.compare(at, label.size(), label) == 0) {
                    span = SourceSpan{span->file, static_cast<uint32_t>(at),
                                      static_cast<uint32_t>(at + label.size())};
                }
            }
        } else if (auto dot = c.sources.text(*span).rfind('.'); dot != std::string_view::npos) {
            span->begin += static_cast<uint32_t>(dot + 1);
        }
    }
    if (!span) {
        if (auto token = operator_token(id)) {
            if (auto symbol = operator_symbol(id)) {
                result.push_back({id, *token, *symbol, false});
            }
        }
        return result;
    }
    auto text = c.sources.text(*span);
    std::optional<Symbol> qualifier;
    if ((node.kind == NodeKind::Type || node.kind == NodeKind::Attribute) &&
        text.find('.') != std::string_view::npos) {
        auto dot = text.find('.');
        qualifier = lookup(text.substr(0, dot), id);
        if (qualifier) {
            result.push_back({id,
                              {span->file, span->begin, span->begin + static_cast<uint32_t>(dot)},
                              *qualifier,
                              false});
        }
        span->begin += static_cast<uint32_t>(text.rfind('.') + 1);
    }
    if (node.kind == NodeKind::Parameter && node.label && node.label != node.name &&
        c.atoms.get(node.label) != "_" && node.span.begin != span->begin) {
        if (auto symbol = symbol_of(id)) {
            result.push_back(
                {id,
                 {node.span.file, node.span.begin,
                  node.span.begin + static_cast<uint32_t>(c.atoms.get(node.label).size())},
                 *symbol,
                 false,
                 false,
                 true});
        }
    }
    auto symbol = symbol_of(id);
    if (!symbol) {
        symbol = builtin(id);
    }
    if (!symbol && qualifier && qualifier->kind != SymbolKind::Module) {
        symbol = Symbol{SymbolKind::AssociatedType, {}};
    }
    if (symbol) {
        Occurrence occurrence{id, *span, *symbol, symbol->declaration == id};
        occurrence.label = node.kind == NodeKind::Argument;
        auto up = parent(id);
        if (up) {
            const auto& outer = c.ast[up];
            occurrence.write = occurrence.declaration ||
                               (outer.kind == NodeKind::Assign && outer.lhs() == id) ||
                               (outer.kind == NodeKind::Unary && outer.op == TokenKind::Amp);
        }
        // `[n]` / `[borrow n]`: the capture and the binding it reads share the name token.
        auto capture = node.kind == NodeKind::Capture ? id : NodeId{};
        if (node.kind == NodeKind::Name && up) {
            auto above = c.ast[up].kind == NodeKind::Unary ? parent(up) : up;
            if (above && c.ast[above].kind == NodeKind::Capture &&
                c.ast[above].name_offset == node.span.begin) {
                capture = above;
            }
        }
        occurrence.shorthand = capture && c.ast[capture].op == TokenKind::Identifier &&
                               !c.semantics.evidence.contains(capture.value);
        auto test = up;
        if (node.kind == NodeKind::PatternBinding && test &&
            c.ast[test].kind == NodeKind::PatternConstructor) {
            test = parent(test);
        }
        occurrence.shorthand |=
            test && c.ast[test].kind == NodeKind::PatternTest && c.ast[test].op == TokenKind::Let;
        result.push_back(occurrence);
    }
    return result;
}

std::optional<Symbol> Snapshot::builtin(NodeId id) const {
    const auto& c = *compilation_;
    const auto& node = c.ast[id];
    if (!node.name) {
        return std::nullopt;
    }
    auto name = c.atoms.get(node.name);
    sem::NodeInfo info;
    if (id.value < c.semantics.info.size()) {
        info = c.semantics.info[id.value];
    }
    switch (node.kind) {
    case NodeKind::Type:
        return builtin_type(c, name) ? std::optional(Symbol{SymbolKind::Type, {}}) : std::nullopt;
    case NodeKind::TypeMember:
        return Symbol{SymbolKind::AssociatedType, {}};
    case NodeKind::PatternConstructor:
        return Symbol{SymbolKind::Case, {}};
    case NodeKind::Argument: {
        // Built-in argument labels have no parameter declaration.
        auto up = parent(id);
        const auto& owner = c.ast[up];
        if (owner.kind == NodeKind::Directive ||
            (owner.kind == NodeKind::Attribute && c.atoms.get(owner.name) == "proof" &&
             proof::parse_backend(name))) {
            return Symbol{SymbolKind::Parameter, {}};
        }
        return std::nullopt;
    }
    case NodeKind::Name:
    case NodeKind::Member: {
        switch (info.resolution) {
        case sem::Resolution::Variant:
            return Symbol{SymbolKind::Case, {}};
        case sem::Resolution::OwnerPayload:
        case sem::Resolution::GuardPayload:
        case sem::Resolution::Pointer:
        case sem::Resolution::SpanCount:
        case sem::Resolution::SpanReborrow:
        case sem::Resolution::Lane:
        case sem::Resolution::Swizzle:
            return Symbol{SymbolKind::Field, {}};
        default:
            break;
        }
        auto up = parent(id);
        if (up && c.ast[up].kind == NodeKind::Call && c.ast[up].callee() == id &&
            node.kind == NodeKind::Name &&
            (name == "print" || name == "assert" || name == "drop")) {
            return Symbol{SymbolKind::Function, {}};
        }
        if (up && c.ast[up].kind == NodeKind::Call && c.ast[up].callee() == id &&
            up.value < c.semantics.info.size()) {
            auto call = c.semantics.info[up.value].resolution;
            if (call == sem::Resolution::Print || call == sem::Resolution::Assert ||
                call == sem::Resolution::Drop || call == sem::Resolution::Primitive ||
                call == sem::Resolution::Cast) {
                return Symbol{
                    call == sem::Resolution::Cast ? SymbolKind::Type : SymbolKind::Function, {}};
            }
            if (call == sem::Resolution::Variant) {
                return Symbol{SymbolKind::Case, {}};
            }
        }
        if (node.kind == NodeKind::Name && builtin_type(c, name)) {
            return Symbol{SymbolKind::Type, {}};
        }
        if (node.kind == NodeKind::Name && name == "result") {
            for (auto current = up; current; current = parent(current)) {
                if (c.ast[current].kind == NodeKind::Contract) {
                    return Symbol{SymbolKind::Local, {}};
                }
            }
        }
        return std::nullopt;
    }
    default:
        return std::nullopt;
    }
}
std::optional<Symbol> Snapshot::scoped(NodeId use) const {
    const auto& c = *compilation_;
    auto name = c.ast[use].name;
    auto position = c.ast[use].span.begin;
    std::function<std::optional<Symbol>(NodeId, unsigned)> bound =
        [&](NodeId id, unsigned depth) -> std::optional<Symbol> {
        if (!id || depth > 64) {
            return std::nullopt;
        }
        const auto& node = c.ast[id];
        if (node.kind == NodeKind::PatternBinding && node.name == name) {
            return Symbol{SymbolKind::Local, id};
        }
        std::optional<Symbol> result;
        c.ast.for_each_child(id, [&](NodeId child) {
            if (!result && c.ast[child].kind != NodeKind::Block) {
                result = bound(child, depth + 1);
            }
        });
        return result;
    };
    auto declares = [&](NodeId id) -> std::optional<Symbol> {
        const auto& node = c.ast[id];
        switch (node.kind) {
        case NodeKind::Binding:
            if (node.name == name) {
                return Symbol{SymbolKind::Local, id};
            }
            return bound(node.binding_pattern(), 0);
        case NodeKind::Guard:
            return bound(node.condition(), 0);
        case NodeKind::Constant:
            return node.name == name ? std::optional(Symbol{SymbolKind::Local, id}) : std::nullopt;
        default:
            return std::nullopt;
        }
    };
    NodeId inner = use;
    for (auto current = parent(use); current; inner = current, current = parent(current)) {
        const auto& node = c.ast[current];
        switch (node.kind) {
        case NodeKind::Block: {
            std::optional<Symbol> latest;
            for (auto statement : c.ast.children(current)) {
                if (statement == inner || c.ast[statement].span.begin >= position) {
                    break;
                }
                if (auto found = declares(statement)) {
                    latest = found;
                }
            }
            if (latest) {
                return latest;
            }
            break;
        }
        case NodeKind::For:
            if (inner != node.condition()) {
                if (node.loop_pattern()) {
                    if (auto found = bound(node.loop_pattern(), 0)) {
                        return found;
                    }
                } else if (node.name == name) {
                    return Symbol{SymbolKind::Local, current};
                }
            }
            break;
        case NodeKind::SwitchArm:
        case NodeKind::If:
        case NodeKind::IfExpression:
        case NodeKind::While:
        case NodeKind::Guard:
            if (auto found =
                    bound(node.kind == NodeKind::SwitchArm ? current : node.condition(), 0);
                found && inner != node.condition()) {
                return found;
            }
            break;
        case NodeKind::Function:
        case NodeKind::ModelOperation:
        case NodeKind::ModelPredicate:
        case NodeKind::Closure:
        case NodeKind::Quantifier:
        case NodeKind::AttributeDeclaration:
            for (auto parameter : c.ast.children(current)) {
                if (c.ast[parameter].kind == NodeKind::Parameter && c.ast[parameter].name == name) {
                    return Symbol{node.kind == NodeKind::Quantifier ? SymbolKind::Local
                                                                    : SymbolKind::Parameter,
                                  parameter};
                }
            }
            if (node.kind == NodeKind::Closure) {
                for (auto capture : c.ast.children(node.captures())) {
                    // A capture's own initializer reads the enclosing scope, and an effect
                    // capture names a handler, not a binding.
                    const auto& declared = c.ast[capture];
                    if (declared.name == name && !c.semantics.evidence.contains(capture.value) &&
                        !(position >= declared.span.begin && position < declared.span.end)) {
                        return Symbol{SymbolKind::Capture, capture};
                    }
                }
            }
            if (node.kind == NodeKind::Function) {
                auto handler = parent(current);
                if (handler && c.ast[handler].kind == NodeKind::Handler) {
                    for (auto capture : c.ast.children(c.ast[handler].captures())) {
                        if (c.ast[capture].name == name) {
                            return Symbol{SymbolKind::Capture, capture};
                        }
                    }
                }
                return std::nullopt;
            }
            break;
        case NodeKind::ModelState:
            for (auto parameter : c.ast.children(node.generics)) {
                if (c.ast[parameter].name == name) {
                    return Symbol{SymbolKind::Parameter, parameter};
                }
            }
            break;
        default:
            break;
        }
    }
    return std::nullopt;
}
std::optional<SourceSpan> Snapshot::definition(const Symbol& symbol) const {
    if (!symbol.declaration) {
        return std::nullopt;
    }
    if (symbol.kind == SymbolKind::Label) {
        return label_span(symbol.declaration);
    }
    if (auto span = name_span(symbol.declaration)) {
        return span;
    }
    return compilation_->ast[symbol.declaration].span;
}

sem::TypeId Snapshot::type_of(const Symbol& symbol) const {
    const auto& c = *compilation_;
    const auto& semantics = c.semantics;
    if (!symbol.declaration) {
        return {};
    }
    switch (symbol.kind) {
    case SymbolKind::Local:
    case SymbolKind::Parameter: {
        auto function = function_of(symbol.declaration);
        if (!function) {
            return {};
        }
        const auto& owner = semantics.functions[function.value];
        auto found = owner.bindings.find(symbol.declaration.value);
        if (found == owner.bindings.end() || found->second >= owner.locals.size()) {
            return {};
        }
        return owner.locals[found->second].type;
    }
    case SymbolKind::Global:
        for (uint32_t i = 0; i < semantics.global_declarations.size(); ++i) {
            if (semantics.global_declarations[i] == symbol.declaration &&
                i < semantics.globals.size()) {
                return semantics.globals[i].type;
            }
        }
        return {};
    case SymbolKind::Type:
    case SymbolKind::Case:
    case SymbolKind::Field: {
        auto declaration =
            symbol.kind == SymbolKind::Type ? symbol.declaration : parent(symbol.declaration);
        if (symbol.kind == SymbolKind::Field && declaration &&
            c.ast[declaration].kind == NodeKind::EnumCase) {
            auto enumeration = parent(declaration);
            for (uint32_t i = 1; i < semantics.types.size(); ++i) {
                auto type = sem::TypeId{i};
                if (semantics.types[type].declaration != enumeration ||
                    semantics.types[type].definition ||
                    semantics.types[type].kind != sem::TypeKind::Enum) {
                    continue;
                }
                for (const auto& variant :
                     compilation_->semantics.types.enumeration(type).variants) {
                    if (variant.name != c.atoms.get(c.ast[declaration].name)) {
                        continue;
                    }
                    for (size_t slot = 0; slot < variant.payload_labels.size(); ++slot) {
                        if (variant.payload_labels[slot] ==
                            c.atoms.get(c.ast[symbol.declaration].name)) {
                            return compilation_->semantics.types.record(variant.payload)
                                .fields[slot]
                                .type;
                        }
                    }
                }
            }
            return {};
        }
        for (uint32_t i = 1; i < semantics.types.size(); ++i) {
            const auto& type = semantics.types[sem::TypeId{i}];
            if (type.declaration != declaration || type.definition) {
                continue;
            }
            if (symbol.kind != SymbolKind::Field) {
                return sem::TypeId{i};
            }
            if (type.kind != sem::TypeKind::Record) {
                return {};
            }
            auto name = c.atoms.get(c.ast[symbol.declaration].name);
            // Records expand lazily; the snapshot owns its compilation.
            for (const auto& field : compilation_->semantics.types.record(sem::TypeId{i}).fields) {
                if (field.name == name) {
                    return field.type;
                }
            }
        }
        return {};
    }
    case SymbolKind::Capture: {
        auto closure = parent(symbol.declaration);
        auto function = function_of(symbol.declaration);
        if (!function) {
            return {};
        }
        const auto& owner = semantics.functions[function.value];
        if (owner.syntax != closure || !owner.owner ||
            semantics.types[owner.owner].kind != sem::TypeKind::Record) {
            return {};
        }
        auto name = c.atoms.get(c.ast[symbol.declaration].name);
        for (const auto& field : compilation_->semantics.types.record(owner.owner).fields) {
            if (field.name == name) {
                return field.type;
            }
        }
        return {};
    }
    default:
        return {};
    }
}

NodeId Snapshot::type_declaration(sem::TypeId type) const {
    return declaration_of(*compilation_, type);
}
const std::vector<Occurrence>& Snapshot::occurrences_in(FileId file) const {
    static const std::vector<Occurrence> none;
    if (!file || file.value >= index_->files.size()) {
        return none;
    }
    index_file(file);
    auto& entry = index_->files[file.value];
    if (entry.resolved) {
        return entry.occurrences;
    }
    entry.resolved = true;
    const auto& ast = compilation_->ast;
    std::vector<NodeId> stack(entry.roots.rbegin(), entry.roots.rend());
    stack.insert(stack.end(), entry.conditions.rbegin(), entry.conditions.rend());
    while (!stack.empty()) {
        auto id = stack.back();
        stack.pop_back();
        for (auto& occurrence : occurrences(id)) {
            if (occurrence.span.file == file) {
                entry.occurrences.push_back(std::move(occurrence));
            }
        }
        std::vector<NodeId> children;
        ast.for_each_child(id, [&](NodeId child) {
            if (child.value < index_->parents.size() && index_->parents[child.value] == id) {
                children.push_back(child);
            }
        });
        stack.insert(stack.end(), children.rbegin(), children.rend());
    }
    // Declarations first at one position; both names of a shorthand capture stay.
    std::stable_sort(entry.occurrences.begin(), entry.occurrences.end(),
                     [](const Occurrence& a, const Occurrence& b) {
                         return a.span.begin != b.span.begin ? a.span.begin < b.span.begin
                                                             : a.declaration > b.declaration;
                     });
    entry.occurrences.erase(std::unique(entry.occurrences.begin(), entry.occurrences.end(),
                                        [](const Occurrence& a, const Occurrence& b) {
                                            return a.span == b.span &&
                                                   !(a.shorthand && b.shorthand &&
                                                     !(a.symbol == b.symbol));
                                        }),
                            entry.occurrences.end());
    return entry.occurrences;
}
std::vector<Occurrence> Snapshot::references(const Symbol& symbol, size_t limit) const {
    const auto& c = *compilation_;
    std::vector<Occurrence> result;
    if (!symbol.declaration) {
        return result;
    }
    auto home = c.ast[symbol.declaration].span.file;
    std::vector<FileId> files;
    bool scoped = symbol.kind == SymbolKind::Local || symbol.kind == SymbolKind::Parameter ||
                  symbol.kind == SymbolKind::Capture || symbol.kind == SymbolKind::Label ||
                  symbol.kind == SymbolKind::GenericParameter ||
                  symbol.kind == SymbolKind::Module ||
                  (c.ast[symbol.declaration].modifiers & Private);
    if (scoped) {
        files.push_back(home);
    } else if (home && home.value < c.file_scopes.size()) {
        auto module = c.file_scopes[home.value].module;
        for (uint32_t file = 1; file <= c.sources.size(); ++file) {
            const auto& scope = c.file_scopes[file];
            bool visible = scope.module == module;
            for (const auto& import : scope.imports) {
                visible |= import.target == module;
            }
            if (visible) {
                files.push_back(FileId{file});
            }
        }
    }
    // Labels of a `label name: Type` parameter name the label, not the parameter.
    const auto& declared = c.ast[symbol.declaration];
    bool labels = symbol.kind != SymbolKind::Parameter || declared.label == declared.name;
    for (auto file : files) {
        for (const auto& occurrence : occurrences_in(file)) {
            if (result.size() >= limit) {
                break;
            }
            if (occurrence.symbol == symbol && (labels || !occurrence.label)) {
                result.push_back(occurrence);
            }
        }
    }
    std::sort(result.begin(), result.end(), [](const Occurrence& a, const Occurrence& b) {
        return std::tie(a.span.file, a.span.begin) < std::tie(b.span.file, b.span.begin);
    });
    result.erase(
        std::unique(result.begin(), result.end(),
                    [](const Occurrence& a, const Occurrence& b) { return a.span == b.span; }),
        result.end());
    return result;
}
} // namespace yugo::ide
