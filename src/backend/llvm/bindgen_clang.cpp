#include "yugo/c_bindings.h"
#include "yugo/sha256.h"
#include "yugo/target.h"
#include <algorithm>
#include <charconv>
#include <clang/AST/ASTContext.h>
#include <clang/AST/Attr.h>
#include <clang/AST/Decl.h>
#include <clang/AST/Expr.h>
#include <clang/AST/RecordLayout.h>
#include <clang/Basic/Diagnostic.h>
#include <clang/Basic/SourceManager.h>
#include <clang/Basic/TargetInfo.h>
#include <clang/Basic/Version.h>
#include <clang/Frontend/ASTUnit.h>
#include <clang/Lex/Preprocessor.h>
#include <clang/Tooling/Tooling.h>
#include <llvm/ADT/SmallString.h>
#include <llvm/Support/VirtualFileSystem.h>
#include <set>
#include <unordered_map>

namespace yugo::c_bindings {
namespace {
void add_issue(Module& module, Issue issue) {
    if (module.issues.size() < 256) {
        module.issues.push_back(std::move(issue));
    } else if (issue.error) {
        module.issues.back() = std::move(issue);
    }
}
class Dependencies final : public llvm::vfs::ProxyFileSystem {
  public:
    std::set<std::string> missing, present;
    bool overflow = false;
    Dependencies() : ProxyFileSystem(llvm::vfs::createPhysicalFileSystem()) {}
    void observed(const llvm::Twine& path, bool exists) {
        if (missing.size() + present.size() >= 65536) {
            overflow = true;
            return;
        }
        std::filesystem::path absolute(path.str());
        if (absolute.is_relative()) {
            auto directory = getCurrentWorkingDirectory();
            if (directory) {
                absolute = std::filesystem::path(*directory) / absolute;
            }
        }
        (exists ? present : missing).insert(absolute.lexically_normal().string());
    }
    llvm::ErrorOr<llvm::vfs::Status> status(const llvm::Twine& path) override {
        auto result = ProxyFileSystem::status(path);
        if (result && result->isRegularFile()) {
            observed(path, true);
        }
        if (!result) {
            observed(path, false);
        }
        return result;
    }
    llvm::ErrorOr<std::unique_ptr<llvm::vfs::File>>
    openFileForRead(const llvm::Twine& path) override {
        auto result = ProxyFileSystem::openFileForRead(path);
        if (result) {
            auto state = (*result)->status();
            if (state && state->isRegularFile()) {
                observed(path, true);
            }
        }
        if (!result) {
            observed(path, false);
        }
        return result;
    }
    bool exists(const llvm::Twine& path) override {
        return bool(status(path));
    }
};
Location location(const clang::SourceManager& sources, clang::SourceLocation position) {
    auto loc = sources.getPresumedLoc(position);
    return loc.isValid() ? Location{loc.getFilename(), loc.getLine(), loc.getColumn()} : Location{};
}
class Diagnostics final : public clang::DiagnosticConsumer {
    Module& module_;

  public:
    explicit Diagnostics(Module& module) : module_(module) {}
    void HandleDiagnostic(clang::DiagnosticsEngine::Level level,
                          const clang::Diagnostic& diagnostic) override {
        clang::DiagnosticConsumer::HandleDiagnostic(level, diagnostic);
        llvm::SmallString<256> message;
        diagnostic.FormatDiagnostic(message);
        add_issue(module_, {"E0800", std::string(message),
                            diagnostic.hasSourceManager()
                                ? location(diagnostic.getSourceManager(), diagnostic.getLocation())
                                : Location{},
                            level >= clang::DiagnosticsEngine::Error});
    }
};
bool contextual_macro(clang::Preprocessor& preprocessor, const clang::MacroInfo* macro) {
    static const std::set<std::string_view> contextual{
        "__LINE__",      "__FILE__",          "__BASE_FILE__", "__FILE_NAME__",
        "__COUNTER__",   "__INCLUDE_LEVEL__", "__DATE__",      "__TIME__",
        "__TIMESTAMP__", "__func__",          "__FUNCTION__"};
    std::vector<const clang::MacroInfo*> work{macro};
    std::set<const clang::MacroInfo*> seen;
    size_t tokens = 0;
    while (!work.empty()) {
        auto current = work.back();
        work.pop_back();
        if (!seen.insert(current).second) {
            continue;
        }
        for (const auto& token : current->tokens()) {
            if (++tokens > 65536) {
                return true;
            }
            if (auto identifier = token.getIdentifierInfo()) {
                if (contextual.contains(identifier->getName())) {
                    return true;
                }
                if (auto nested = preprocessor.getMacroInfo(identifier)) {
                    work.push_back(nested);
                }
            }
        }
    }
    return false;
}
// Object-like macros that annotate or qualify declarations (`__attribute__((...))`, `static`,
// `const`) rather than name a value: a value probe would not compile.
bool declaration_macro(const clang::MacroInfo* macro) {
    for (const auto& token : macro->tokens()) {
        switch (token.getKind()) {
        case clang::tok::kw___attribute:
        case clang::tok::kw___declspec:
        case clang::tok::kw_asm:
        case clang::tok::kw_typedef:
        case clang::tok::kw_static:
        case clang::tok::kw_extern:
        case clang::tok::kw_inline:
        case clang::tok::kw_const:
        case clang::tok::kw_volatile:
        case clang::tok::kw_restrict:
        case clang::tok::kw_register:
        case clang::tok::kw_struct:
        case clang::tok::kw_union:
        case clang::tok::kw_enum:
        case clang::tok::kw__Noreturn:
        case clang::tok::kw__Alignas:
        case clang::tok::kw__Thread_local:
            return true;
        default:
            break;
        }
    }
    return false;
}
bool supported_attributes(const clang::Decl* declaration) {
    static const std::set<std::string_view> supported{"packed",
                                                      "aligned",
                                                      "deprecated",
                                                      "unused",
                                                      "warn_unused_result",
                                                      "visibility",
                                                      "asm",
                                                      "__asm__",
                                                      "noreturn",
                                                      "always_inline",
                                                      "gnu_inline",
                                                      "noinline",
                                                      "flatten",
                                                      "weak",
                                                      "cold",
                                                      "hot",
                                                      "nonnull",
                                                      "returns_nonnull",
                                                      "malloc",
                                                      "alloc_size",
                                                      "alloc_align",
                                                      "format",
                                                      "format_arg",
                                                      "pure",
                                                      "const",
                                                      "leaf",
                                                      "retain",
                                                      "used",
                                                      "section",
                                                      "alias",
                                                      "weakref",
                                                      "unavailable",
                                                      "availability"};
    for (const auto* attribute : declaration->attrs()) {
        if (attribute->isImplicit()) {
            continue;
        }
        auto spelling = attribute->getSpelling();
        if (!spelling || !supported.contains(spelling)) {
            return false;
        }
    }
    return true;
}
// C tags occupy a separate namespace. A request for `struct stat` must
// select the record without also pulling in the function named `stat`.
class AllowList {
    struct Pattern {
        std::string_view spelling, tag, name;
        bool glob;
        bool matched = false;
    };
    std::vector<Pattern> patterns_;

  public:
    explicit AllowList(const Request& request) {
        patterns_.reserve(request.allow.size());
        for (std::string_view spelling : request.allow) {
            auto split = spelling.find_first_of(" \t");
            auto tag = spelling.substr(0, split);
            auto name = spelling;
            if (split != spelling.npos && (tag == "struct" || tag == "union" || tag == "enum")) {
                auto start = spelling.find_first_not_of(" \t", split);
                name = start == spelling.npos ? std::string_view{} : spelling.substr(start);
            } else {
                tag = {};
            }
            patterns_.push_back({spelling, tag, name, name.find('*') != name.npos});
        }
    }
    bool matches(std::string_view name, std::string_view tag = {}) {
        if (name.empty()) {
            return false;
        }
        bool found = false;
        for (auto& pattern : patterns_) {
            if (!pattern.tag.empty() && tag != pattern.tag) {
                continue;
            }
            if (pattern.glob ? (!found && glob_match(name, pattern.name)) : name == pattern.name) {
                pattern.matched = true;
                found = true;
            }
        }
        return found;
    }
    void diagnose_unmatched(Module& module) const {
        for (const auto& pattern : patterns_) {
            if (!pattern.matched && !pattern.glob) {
                add_issue(module, {"W0800",
                                   "no C declaration matches allow entry '" +
                                       std::string(pattern.spelling) + "'",
                                   {},
                                   false});
            }
        }
    }
};
class Importer {
    Module& module_;
    const Request& request_;
    clang::ASTContext& context_;
    std::unordered_map<const void*, TypeId> types_;
    std::vector<std::pair<TypeId, TypeId>> qualified_records_;
    std::string helper_prefix() const {
        std::string identity =
            module_.target + "\n" + request_.directory.string() + "\n" + request_.standard;
        for (const auto& header : request_.headers) {
            identity += "\n" + header;
        }
        for (const auto& argument : request_.arguments) {
            identity += "\n" + argument;
        }
        return "__yg_c_" + sha256_hex(identity).substr(0, 16) + "_";
    }
    void accessor(std::string name, clang::QualType value, clang::QualType receiver,
                  std::string expression, Location where, bool writable) {
        auto plain = value;
        if (auto atomic = value->getAs<clang::AtomicType>()) {
            plain = atomic->getValueType();
        }
        plain = plain.getUnqualifiedType();
        if (plain->isArrayType() || plain->isFunctionType()) {
            return;
        }
        auto value_id = type(plain);
        if (!value_id) {
            return;
        }
        for (bool setter : {false, true}) {
            if (setter && !writable) {
                continue;
            }
            Type signature;
            signature.kind = Kind::Function;
            signature.result = setter ? type(context_.VoidTy) : value_id;
            std::string parameters, body = expression;
            if (!receiver.isNull()) {
                auto pointee = setter ? receiver : receiver.withConst();
                signature.parameters.push_back(type(context_.getPointerType(pointee)));
                parameters = "p";
                context_.getPointerType(pointee).getAsStringInternal(parameters,
                                                                     context_.getPrintingPolicy());
            }
            if (setter) {
                signature.parameters.push_back(value_id);
                std::string parameter = "value";
                plain.getAsStringInternal(parameter, context_.getPrintingPolicy());
                parameters += (parameters.empty() ? "" : ", ") + parameter;
                body += " = value";
            } else {
                body = "return " + body;
            }
            Declaration declaration;
            declaration.name = name + (setter ? "_set" : "_get");
            declaration.symbol = helper_prefix() + declaration.name;
            declaration.location = where;
            declaration.type = TypeId{static_cast<uint32_t>(module_.types.size())};
            module_.types.push_back(std::move(signature));
            auto prototype =
                declaration.symbol + "(" + (parameters.empty() ? "void" : parameters) + ")";
            (setter ? context_.VoidTy : plain)
                .getAsStringInternal(prototype, context_.getPrintingPolicy());
            declaration.helper = prototype + " { " + body + "; }\n";
            module_.declarations.push_back(std::move(declaration));
        }
    }

  public:
    Importer(Module& module, const Request& request, clang::ASTContext& context)
        : module_(module), request_(request), context_(context) {}
    void finish() {
        // A qualified self-pointer may be visited while its record is incomplete
        // in this graph. Resolve the view only after all canonical nodes are filled.
        for (auto [qualified, canonical] : qualified_records_) {
            auto qualifiers = module_.types[qualified.value].qualifiers;
            module_.types[qualified.value] = module_.types[canonical.value];
            module_.types[qualified.value].qualifiers |= qualifiers;
        }
    }
    void constant(clang::VarDecl* variable, std::string name, Location where) {
        Declaration result;
        result.kind = DeclarationKind::Constant;
        result.name = std::move(name);
        result.location = std::move(where);
        auto expression = variable->getInit();
        if (!expression) {
            return;
        }
        // Only a macro named exactly reports an unsupported value; a `*` pattern skips it.
        auto unsupported = [&](std::string message) {
            if (named(result.name, request_.allow)) {
                add_issue(module_, {"E0802", result.name + ": " + message, result.location, true});
            }
        };
        if (auto string = llvm::dyn_cast<clang::StringLiteral>(expression->IgnoreParenImpCasts())) {
            if (!string->isOrdinary()) {
                unsupported("wide C string macros are unsupported");
                return;
            }
            if (std::any_of(string->getBytes().begin(), string->getBytes().end(),
                            [](unsigned char byte) { return byte >= 128; })) {
                unsupported("non-ASCII C string macros require a byte-oriented C shim");
                return;
            }
            Type string_type;
            string_type.kind = Kind::String;
            result.type = TypeId{static_cast<uint32_t>(module_.types.size())};
            module_.types.push_back(string_type);
            result.value = "\"";
            static const char hex[] = "0123456789abcdef";
            for (unsigned char byte : string->getBytes()) {
                if (byte == '\\' || byte == '"') {
                    result.value += '\\';
                    result.value += byte;
                } else if (byte < 32 || byte == 127) {
                    result.value += std::string("\\u{") + hex[byte >> 4] + hex[byte & 15] + "}";
                } else {
                    result.value += byte;
                }
            }
            result.value += "\"";
        } else {
            clang::Expr::EvalResult evaluation;
            if (!expression->EvaluateAsRValue(evaluation, context_) || evaluation.HasSideEffects ||
                (!evaluation.Val.isInt() && !evaluation.Val.isFloat())) {
                unsupported("macro requires an authored typed C shim");
                return;
            }
            result.type = type(variable->getType());
            llvm::SmallString<64> value;
            if (evaluation.Val.isInt()) {
                evaluation.Val.getInt().toString(value, 10);
                result.value = std::string(value);
                if (module_.types[result.type.value].kind == Kind::Bool) {
                    result.value = evaluation.Val.getInt().isZero() ? "false" : "true";
                }
            } else {
                auto floating = evaluation.Val.getFloat();
                if (floating.isNaN()) {
                    result.value = "(0.0 / 0.0)";
                } else if (floating.isInfinity()) {
                    result.value = floating.isNegative() ? "(-1.0 / 0.0)" : "(1.0 / 0.0)";
                } else {
                    floating.toString(value);
                    result.value = std::string(value);
                    if (result.value.find_first_of(".eE") == std::string::npos) {
                        result.value += ".0";
                    }
                }
            }
        }
        module_.declarations.push_back(std::move(result));
    }
    TypeId type(clang::QualType qualified, unsigned depth = 0) {
        auto canonical = context_.getCanonicalType(qualified);
        if (!qualified->isIncompleteType() && !qualified->isFunctionType() &&
            !qualified->isVariablyModifiedType() && !qualified->isVoidType()) {
            auto original = context_.getTypeInfoInChars(qualified);
            auto normalized = context_.getTypeInfoInChars(canonical);
            if (original.Width != normalized.Width || original.Align != normalized.Align) {
                auto key = qualified.getAsOpaquePtr();
                if (auto found = types_.find(key); found != types_.end()) {
                    return found->second;
                }
                Type rejected;
                rejected.spelling = qualified.getAsString();
                rejected.unsupported = "a C typedef changes storage layout; use an authored C shim";
                TypeId id{static_cast<uint32_t>(module_.types.size())};
                types_[key] = id;
                module_.types.push_back(std::move(rejected));
                return id;
            }
        }
        qualified = canonical;
        auto key = qualified.getAsOpaquePtr();
        if (auto found = types_.find(key); found != types_.end()) {
            return found->second;
        }
        if (depth > request_.depth_limit || module_.types.size() >= request_.declaration_limit) {
            add_issue(module_, {"E0801", "C type graph exceeds the configured limit", {}, true});
            return {};
        }
        TypeId id{static_cast<uint32_t>(module_.types.size())};
        module_.types.push_back({});
        types_[key] = id; // Install before recursion: pointers can refer to their own record.
        Type result;
        // Qualified records share nominal identity and helper declarations with the
        // unqualified definition; qualifiers remain on each pointer's pointee.
        if ((qualified->isRecordType() || qualified->isAtomicType()) &&
            qualified.hasLocalQualifiers()) {
            auto base = type(qualified.getUnqualifiedType(), depth + 1);
            if (base) {
                result = module_.types[base.value];
                qualified_records_.emplace_back(id, base);
            }
            result.qualifiers |= (qualified.isConstQualified() ? Const : 0u) |
                                 (qualified.isVolatileQualified() ? Volatile : 0u) |
                                 (qualified.isRestrictQualified() ? Restrict : 0u);
            module_.types[id.value] = std::move(result);
            return id;
        }
        result.spelling = qualified.getAsString();
        result.qualifiers = (qualified.isConstQualified() ? Const : 0u) |
                            (qualified.isVolatileQualified() ? Volatile : 0u) |
                            (qualified.isRestrictQualified() ? Restrict : 0u);
        auto plain = qualified.getTypePtr();
        if (qualified.getAddressSpace() != clang::LangAS::Default) {
            result.unsupported = "non-default C address space";
        } else if (auto atomic = plain->getAs<clang::AtomicType>()) {
            result.qualifiers |= Atomic;
            result.element = type(atomic->getValueType(), depth + 1);
            result.kind = Kind::Record;
            result.helper_only = true;
            result.name = "__c_atomic_" + sha256_hex(result.spelling).substr(0, 12);
        } else if (plain->isVoidType()) {
            result.kind = Kind::Void;
        } else if (plain->isBooleanType()) {
            result.kind = Kind::Bool;
        } else if (plain->isIntegerType() || plain->isEnumeralType()) {
            auto integer = qualified;
            if (auto enumeration = plain->getAs<clang::EnumType>()) {
                integer = enumeration->getDecl()->getIntegerType();
            }
            if (integer.isNull()) {
                result.unsupported = "incomplete C enum";
            } else {
                result.bits = context_.getTypeSize(integer);
                result.signed_integer = integer->isSignedIntegerType();
                bool supported =
                    result.bits == 8 || result.bits == 16 || result.bits == 32 || result.bits == 64;
                result.kind = supported && !llvm::isa<clang::BitIntType>(plain) ? Kind::Integer
                                                                                : Kind::Unsupported;
            }
        } else if (plain->isSpecificBuiltinType(clang::BuiltinType::Float) ||
                   plain->isSpecificBuiltinType(clang::BuiltinType::Double)) {
            result.kind = Kind::Float;
            result.bits = context_.getTypeSize(qualified);
        } else if (auto pointer = plain->getAs<clang::PointerType>()) {
            result.kind = Kind::Pointer;
            result.element = type(pointer->getPointeeType(), depth + 1);
        } else if (auto vector = llvm::dyn_cast<clang::ExtVectorType>(plain)) {
            result.kind = Kind::Vector;
            result.element = type(vector->getElementType(), depth + 1);
            result.count = vector->getNumElements();
        } else if (auto array = context_.getAsArrayType(qualified)) {
            result.kind = Kind::Array;
            result.element = type(array->getElementType(), depth + 1);
            if (auto constant = llvm::dyn_cast<clang::ConstantArrayType>(array)) {
                result.count = constant->getSize().getLimitedValue();
            } else if (llvm::isa<clang::IncompleteArrayType>(array)) {
                result.incomplete = true;
            } else {
                result.kind = Kind::Unsupported;
                result.unsupported = "variable-length C array";
            }
        } else if (auto function = plain->getAs<clang::FunctionProtoType>()) {
            result.kind = Kind::Function;
            result.result = type(function->getReturnType(), depth + 1);
            result.variadic = function->isVariadic();
            for (auto parameter : function->param_types()) {
                result.parameters.push_back(type(parameter, depth + 1));
            }
            if (function->getCallConv() == clang::CC_X86StdCall &&
                context_.getTargetInfo().getTriple().isOSWindows()) {
                result.stdcall = true;
            } else if (function->getCallConv() != clang::CC_C) {
                result.unsupported = "unsupported C calling convention";
            }
        } else if (auto record = plain->getAs<clang::RecordType>()) {
            result.kind = Kind::Record;
            auto declaration = record->getDecl();
            result.location = location(context_.getSourceManager(), declaration->getLocation());
            result.name = declaration->getNameAsString();
            if (result.name.empty()) {
                result.name = "__c_record_" + std::to_string(id.value);
            }
            result.union_layout = declaration->isUnion();
            auto definition = declaration->getDefinition();
            result.incomplete = !definition;
            if (definition) {
                if (!supported_attributes(definition)) {
                    result.unsupported = "unvalidated C record attribute; use an authored C shim";
                }
                const auto& layout = context_.getASTRecordLayout(definition);
                result.size = layout.getSize().getQuantity();
                result.alignment = layout.getAlignment().getQuantity();
                result.natural_alignment = layout.getUnadjustedAlignment().getQuantity();
                result.helper_only = definition->field_empty();
                unsigned index = 0;
                for (auto field : definition->fields()) {
                    Field entry;
                    if (!supported_attributes(field)) {
                        result.unsupported =
                            "unvalidated C field attribute; use an authored C shim";
                    }
                    entry.name = field->getNameAsString();
                    entry.type = type(field->getType(), depth + 1);
                    entry.bit_offset = layout.getFieldOffset(index++);
                    entry.bitfield = field->isBitField();
                    entry.bit_width = entry.bitfield ? field->getBitWidthValue() : 0;
                    entry.anonymous = field->isAnonymousStructOrUnion();
                    entry.flexible =
                        field->getType()->isIncompleteArrayType() ||
                        (context_.getAsConstantArrayType(field->getType()) &&
                         context_.getAsConstantArrayType(field->getType())->getSize() == 0);
                    entry.location = location(context_.getSourceManager(), field->getLocation());
                    result.helper_only |=
                        field->getType()->isAtomicType() ||
                        (entry.type && module_.types[entry.type.value].helper_only) ||
                        (entry.bitfield && field->getType().isVolatileQualified());
                    result.fields.push_back(std::move(entry));
                }
            }
        }
        if (result.kind != Kind::Record && result.kind != Kind::Function &&
            result.kind != Kind::Void && !plain->isIncompleteType() &&
            !plain->isVariablyModifiedType()) {
            auto info = context_.getTypeInfoInChars(qualified);
            result.size = info.Width.getQuantity();
            result.alignment = info.Align.getQuantity();
            result.natural_alignment = result.alignment;
        }
        if (result.kind == Kind::Unsupported && result.unsupported.empty()) {
            result.unsupported = "unsupported C representation: " + result.spelling;
        }
        if (plain->isAtomicType()) {
            auto info = context_.getTypeInfoInChars(qualified);
            result.size = info.Width.getQuantity();
            result.alignment = result.natural_alignment = info.Align.getQuantity();
        }
        module_.types[id.value] = std::move(result);
        if (auto atomic = plain->getAs<clang::AtomicType>()) {
            auto name = module_.types[id.value].name;
            accessor(name, atomic->getValueType(), qualified, "*p", {}, true);
        } else if (auto record = plain->getAs<clang::RecordType>();
                   record && module_.types[id.value].helper_only) {
            auto name = module_.types[id.value].name;
            auto definition = record->getDecl()->getDefinition();
            for (auto field : definition->fields()) {
                if (field->getName().empty()) {
                    continue;
                }
                auto field_name = field->getNameAsString();
                accessor(name + "_" + field_name, field->getType(), qualified, "p->" + field_name,
                         location(context_.getSourceManager(), field->getLocation()),
                         !field->getType().isConstQualified());
            }
        }
        return id;
    }
    void declaration(clang::NamedDecl* declaration, AllowList& allow) {
        if (declaration->isImplicit() || declaration->getLocation().isInvalid()) {
            return;
        }
        auto name = declaration->getNameAsString();
        if (auto enumeration = llvm::dyn_cast<clang::EnumDecl>(declaration)) {
            bool whole_enum = allow.matches(name, "enum");
            if (whole_enum && enumeration->isCompleteDefinition()) {
                Declaration alias;
                alias.kind = DeclarationKind::Alias;
                alias.name = name;
                alias.type = type(context_.getCanonicalTypeDeclType(enumeration));
                alias.location = location(context_.getSourceManager(), enumeration->getLocation());
                module_.declarations.push_back(std::move(alias));
            }
            for (auto constant : enumeration->enumerators()) {
                if (allow.matches(constant->getNameAsString()) || whole_enum) {
                    Declaration item;
                    item.kind = DeclarationKind::Constant;
                    item.name = constant->getNameAsString();
                    item.type = type(context_.getCanonicalTypeDeclType(enumeration));
                    llvm::SmallString<32> value;
                    constant->getInitVal().toString(value, 10);
                    item.value = std::string(value);
                    item.location = location(context_.getSourceManager(), constant->getLocation());
                    module_.declarations.push_back(std::move(item));
                }
            }
            return;
        }
        auto record = llvm::dyn_cast<clang::RecordDecl>(declaration);
        if (!allow.matches(name, record ? (record->isUnion() ? "union" : "struct") : "")) {
            return;
        }
        if (module_.declarations.size() >= request_.declaration_limit) {
            add_issue(module_, {"E0801", "C declaration limit exceeded", {}, true});
            return;
        }
        if (!supported_attributes(declaration)) {
            add_issue(module_,
                      {"E0802",
                       name + ": unvalidated C declaration attribute; use an authored C shim",
                       location(context_.getSourceManager(), declaration->getLocation()), true});
            return;
        }
        Declaration result;
        result.name = result.symbol = name;
        result.location = location(context_.getSourceManager(), declaration->getLocation());
        if (auto function = llvm::dyn_cast<clang::FunctionDecl>(declaration)) {
            if (function != function->getMostRecentDecl()) {
                return;
            }
            result.kind = DeclarationKind::Function;
            result.type = type(function->getType());
            result.inline_function =
                function->isInlined() || function->getStorageClass() == clang::SC_Static;
            for (auto parameter : function->parameters()) {
                if (!supported_attributes(parameter)) {
                    add_issue(module_,
                              {"E0802",
                               name + ": unvalidated parameter attributes require a C shim",
                               result.location, true});
                }
            }
            if (auto label = function->getAttr<clang::AsmLabelAttr>()) {
                result.symbol = std::string(1, '\1') + label->getLabel().str();
            }
            if (result.inline_function) {
                auto definition = function->getDefinition();
                if (!definition) {
                    add_issue(module_,
                              {"E0802",
                               name + ": an inline/static import requires its C definition",
                               result.location, true});
                    return;
                }
                std::vector<const clang::Stmt*> work{definition->getBody()};
                size_t statements = 0;
                while (!work.empty()) {
                    auto statement = work.back();
                    work.pop_back();
                    if (!statement) {
                        continue;
                    }
                    if (++statements > 65536) {
                        add_issue(module_,
                                  {"E0801", name + ": inline helper inspection limit exceeded",
                                   result.location, true});
                        return;
                    }
                    if (auto call = llvm::dyn_cast<clang::CallExpr>(statement)) {
                        if (auto callee = call->getDirectCallee()) {
                            auto called = callee->getNameAsString();
                            if (callee->hasAttr<clang::ReturnsTwiceAttr>() ||
                                called == "__builtin_return_address" ||
                                called == "__builtin_frame_address" ||
                                called == "__builtin_dwarf_cfa" ||
                                called.starts_with("__builtin_alloca") ||
                                called == "__builtin_apply" || called == "__builtin_return" ||
                                called == "__builtin_longjmp") {
                                add_issue(
                                    module_,
                                    {"E0802",
                                     name +
                                         ": caller-frame operations require an authored C bridge",
                                     result.location, true});
                                return;
                            }
                        }
                    }
                    for (auto child : statement->children()) {
                        work.push_back(child);
                    }
                }
                result.symbol = helper_prefix() + name;
                std::string prototype = result.symbol + "(", call = name + "(";
                for (unsigned i = 0; i < function->getNumParams(); ++i) {
                    std::string parameter = "p" + std::to_string(i);
                    call += (i ? ", " : "") + parameter;
                    function->getParamDecl(i)->getType().getAsStringInternal(
                        parameter, context_.getPrintingPolicy());
                    prototype += (i ? ", " : "") + parameter;
                }
                prototype += function->getNumParams() ? ")" : "void)";
                call += ")";
                function->getReturnType().getAsStringInternal(prototype,
                                                              context_.getPrintingPolicy());
                result.helper = prototype + " { " +
                                (function->getReturnType()->isVoidType() ? "" : "return ") + call +
                                "; }\n";
            }
        } else if (auto variable = llvm::dyn_cast<clang::VarDecl>(declaration)) {
            if (variable != variable->getMostRecentDecl()) {
                return;
            }
            if (variable->getType()->isAtomicType() &&
                variable->getStorageClass() != clang::SC_Static &&
                variable->getTLSKind() == clang::VarDecl::TLS_None) {
                accessor(name, variable->getType(), {}, name, result.location,
                         !variable->getType().isConstQualified());
                return;
            }
            result.kind = DeclarationKind::Global;
            result.type = type(variable->getType());
            result.thread_local_storage = variable->getTLSKind() != clang::VarDecl::TLS_None;
            if (auto label = variable->getAttr<clang::AsmLabelAttr>()) {
                result.symbol = std::string(1, '\1') + label->getLabel().str();
            }
            if (variable->getStorageClass() == clang::SC_Static) {
                add_issue(module_, {"E0802", "header-local C global requires a helper: " + name,
                                    result.location, true});
            }
        } else if (auto alias = llvm::dyn_cast<clang::TypedefNameDecl>(declaration)) {
            result.kind = DeclarationKind::Alias;
            result.type = type(alias->getUnderlyingType());
        } else if (record) {
            type(context_.getCanonicalTypeDeclType(record));
            return;
        } else {
            return;
        }
        module_.declarations.push_back(std::move(result));
    }
};
} // namespace
Module import_clang(const Request& request) {
    Module result;
    result.provider = "clang-" CLANG_VERSION_STRING;
    result.target = request.target;
    if (request.headers.size() > 256 || request.allow.size() > 256 ||
        request.arguments.size() > 512 || request.declaration_limit > 65536 ||
        request.depth_limit > 256 || request.output_limit > 32 * 1024 * 1024) {
        add_issue(result, {"E0801", "C binding request exceeds the supported limits", {}, true});
        return result;
    }
    for (const auto* list : {&request.headers, &request.allow, &request.arguments}) {
        for (const auto& value : *list) {
            if (value.size() > 4096 || value.find('\0') != std::string::npos) {
                add_issue(result,
                          {"E0801", "C binding argument exceeds the supported limits", {}, true});
                return result;
            }
        }
    }
    bool value_argument = false;
    for (const auto& argument : request.arguments) {
        if (value_argument) {
            value_argument = false;
            continue;
        }
        if (argument == "-I" || argument == "-D" || argument == "-U" || argument == "-isystem" ||
            argument == "-iquote" || argument == "-idirafter" || argument == "-include" ||
            argument == "-imacros" || argument == "-isysroot" || argument == "--sysroot") {
            value_argument = true;
        } else if (!(argument.starts_with("-I") || argument.starts_with("-D") ||
                     argument.starts_with("-U") || argument.starts_with("--sysroot=") ||
                     argument.starts_with("-resource-dir=") || argument.starts_with("-mcpu=") ||
                     argument.starts_with("-march=") || argument.starts_with("-fpack-struct=") ||
                     argument == "-nostdinc" || argument == "-nostdlibinc" ||
                     argument == "-ffreestanding" || argument == "-fno-builtin" ||
                     argument == "-msse2" || argument == "-mno-sse2" || argument == "-mno-mmx" ||
                     argument == "-mno-sse" || argument == "-fshort-enums" ||
                     argument == "-fsigned-char" || argument == "-funsigned-char" ||
                     argument == "-fms-extensions" || argument == "-fPIC" || argument == "-O0" ||
                     argument == "-O1" || argument == "-O2" || argument == "-O3" ||
                     argument == "-Os" || argument == "-Oz")) {
            add_issue(result, {"E0800", "unsupported C binding option: " + argument, {}, true});
        }
    }
    if (value_argument) {
        add_issue(result, {"E0800", "missing value for C binding option", {}, true});
    }
    if (!result.ok()) {
        return result;
    }
    if (request.allow.empty() || (request.headers.empty() && request.source_unit.empty())) {
        add_issue(result,
                  {"E0800", "C bindings require headers and a declaration allowlist", {}, true});
        return result;
    }
    std::string source;
    for (const auto& header : request.headers) {
        if (header.find_first_of("\"\r\n") != std::string::npos) {
            add_issue(result, {"E0800", "invalid C header path", {}, true});
            return result;
        }
        source += "#include \"" + header + "\"\n";
    }
    if (!request.source_unit.empty()) {
        std::string error;
        auto contents =
            read_file(request.directory / request.source_unit, error, request.output_limit);
        if (!contents) {
            add_issue(result, {"E0800", error, {}, true});
            return result;
        }
        source = std::move(*contents);
        result.dependencies.push_back(
            {(request.directory / request.source_unit).lexically_normal().string(),
             sha256_hex(source), true});
    }
    std::vector<std::string> arguments{"--no-default-config",
                                       "-x",
                                       "c",
                                       "-std=" + request.standard,
                                       "-Werror=unknown-attributes",
                                       "-Werror=ignored-attributes"};
    if (!request.target.empty()) {
        if (request.target == "x86_64-windows" || request.target == "amd64-windows" ||
            request.target == "x86_64-pc-windows-msvc" ||
            request.target == "amd64-pc-windows-msvc") {
            arguments.push_back("--target=x86_64-pc-windows-msvc");
            arguments.push_back("-ffreestanding");
        } else {
            // Clang reads the short macOS spelling as an unknown vendor and
            // defaults to the SDK version. Keep explicit versioned triples intact.
            TargetInfo target;
            target.triple = request.target;
            bool resolved = resolve_target(target).empty();
            bool canonicalize = resolved && (target.os == OperatingSystem::MacOS ||
                                             target.architecture == Architecture::X86);
            if (resolved && target.architecture == Architecture::X86) {
                arguments.insert(arguments.end(), {"-march=i686", "-msse2", "-ffreestanding"});
            }
            arguments.push_back("--target=" +
                                (canonicalize ? target_llvm_triple(target) : request.target));
        }
    }
    arguments.insert(arguments.end(), request.arguments.begin(), request.arguments.end());
    Diagnostics diagnostics(result);
    auto filesystem = llvm::makeIntrusiveRefCnt<Dependencies>();
    if (!request.directory.empty()) {
        auto error = filesystem->setCurrentWorkingDirectory(request.directory.string());
        if (error) {
            add_issue(result,
                      {"E0800", "invalid C compilation directory: " + error.message(), {}, true});
            return result;
        }
    }
    auto filename = (request.directory /
                     (request.source_unit.empty() ? "__yugo_bindings__.c" : request.source_unit))
                        .string();
    auto ast = clang::tooling::buildASTFromCodeWithArgs(
        source, arguments, filename, request.clang.empty() ? "clang" : request.clang,
        std::make_shared<clang::PCHContainerOperations>(),
        clang::tooling::getClangStripDependencyFileAdjuster(), {}, &diagnostics, filesystem);
    if (!ast || !result.ok()) {
        return result;
    }
    AllowList allow(request);
    std::vector<std::pair<std::string, Location>> macros;
    for (const auto& entry : ast->getPreprocessor().macros()) {
        auto name = entry.first->getName().str();
        auto macro = ast->getPreprocessor().getMacroInfo(entry.first);
        if (!macro || !allow.matches(name)) {
            continue;
        }
        auto where = location(ast->getSourceManager(), macro->getDefinitionLoc());
        if (where.file.empty() || where.file.starts_with("<")) {
            continue;
        }
        if (macro->isFunctionLike() || macro->tokens_empty() || declaration_macro(macro) ||
            contextual_macro(ast->getPreprocessor(), macro)) {
            // A `*` pattern also matches include guards, feature flags and annotation macros,
            // which have no value to import: skip them. A macro named exactly is a request.
            if (named(name, request.allow)) {
                add_issue(result,
                          {"E0802",
                           name + ": function-like, contextual or non-value macros require an "
                                  "authored typed C shim",
                           where, true});
            }
        } else {
            macros.emplace_back(name, where);
        }
        if (macros.size() + result.issues.size() >= request.declaration_limit) {
            add_issue(result,
                      {"E0801", "C macro selection exceeds the configured limit", {}, true});
            break;
        }
    }
    std::sort(macros.begin(), macros.end(),
              [](const auto& a, const auto& b) { return a.first < b.first; });
    if (!macros.empty() && result.ok()) {
        // Probes are locals, so a macro naming a variable parses and then fails evaluation
        // like any other non-constant value instead of breaking the whole import.
        source += "static void __yg_c_macro_probes(void) {\n";
        for (size_t i = 0; i < macros.size(); ++i) {
            source +=
                "__auto_type __yg_c_macro_" + std::to_string(i) + " = (" + macros[i].first + ");\n";
        }
        source += "}\n";
        ast = clang::tooling::buildASTFromCodeWithArgs(
            source, arguments, filename, request.clang.empty() ? "clang" : request.clang,
            std::make_shared<clang::PCHContainerOperations>(),
            clang::tooling::getClangStripDependencyFileAdjuster(), {}, &diagnostics, filesystem);
        if (!ast || !result.ok()) {
            return result;
        }
    }
    result.target = ast->getASTContext().getTargetInfo().getTriple().str();
    for (auto [file, cache] : llvm::make_range(ast->getSourceManager().fileinfo_begin(),
                                               ast->getSourceManager().fileinfo_end())) {
        if (auto buffer = cache->getBufferDataIfLoaded()) {
            auto path = std::filesystem::path(file.getName().str());
            if (request.source_unit.empty() && path == std::filesystem::path(filename)) {
                continue;
            }
            if (path.is_relative()) {
                path = (request.directory.empty() ? std::filesystem::current_path()
                                                  : request.directory) /
                       path;
            }
            result.dependencies.push_back(
                {path.lexically_normal().string(),
                 sha256_hex(std::string_view(buffer->data(), buffer->size())), true});
        }
    }
    std::set<std::string> loaded;
    for (const auto& dependency : result.dependencies) {
        loaded.insert(dependency.path);
    }
    for (const auto& path : filesystem->present) {
        if (path == filename || loaded.contains(path)) {
            continue;
        }
        std::string error;
        auto contents = read_file(path, error, 128 * 1024 * 1024);
        if (!contents) {
            add_issue(result, {"E0808",
                               "a C include probe changed or exceeded the input limit: " + path,
                               {},
                               true});
            continue;
        }
        result.dependencies.push_back({path, sha256_hex(*contents), true});
    }
    for (const auto& path : filesystem->missing) {
        if (std::filesystem::path(path) != std::filesystem::path(filename)) {
            result.dependencies.push_back({path, {}, false});
        }
    }
    if (filesystem->overflow) {
        add_issue(result, {"E0801", "C include probe limit exceeded", {}, true});
    }
    std::sort(result.dependencies.begin(), result.dependencies.end(),
              [](const auto& a, const auto& b) { return a.path < b.path; });
    if (!request.source_unit.empty()) {
        return result;
    }
    Importer importer(result, request, ast->getASTContext());
    std::vector<clang::NamedDecl*> roots;
    auto probe = [&](clang::VarDecl* variable) {
        auto name = variable->getNameAsString();
        auto suffix = std::string_view(name).substr(13);
        unsigned index = 0;
        auto parsed = std::from_chars(suffix.data(), suffix.data() + suffix.size(), index);
        if (name.starts_with("__yg_c_macro_") && parsed.ec == std::errc{} &&
            index < macros.size()) {
            importer.constant(variable, macros[index].first, macros[index].second);
        }
    };
    for (auto declaration : ast->getASTContext().getTranslationUnitDecl()->decls()) {
        if (auto named = llvm::dyn_cast<clang::NamedDecl>(declaration)) {
            auto function = llvm::dyn_cast<clang::FunctionDecl>(named);
            if (function && function->getNameAsString() == "__yg_c_macro_probes") {
                if (auto body = llvm::dyn_cast_or_null<clang::CompoundStmt>(function->getBody())) {
                    for (auto statement : body->body()) {
                        if (auto declarations = llvm::dyn_cast<clang::DeclStmt>(statement)) {
                            for (auto local : declarations->decls()) {
                                if (auto variable = llvm::dyn_cast<clang::VarDecl>(local)) {
                                    probe(variable);
                                }
                            }
                        }
                    }
                }
                continue;
            }
            roots.push_back(named);
        }
    }
    std::stable_sort(roots.begin(), roots.end(),
                     [](auto a, auto b) { return a->getNameAsString() < b->getNameAsString(); });
    for (auto declaration : roots) {
        importer.declaration(declaration, allow);
    }
    importer.finish();
    if (request.source_unit.empty() && result.declarations.empty() && result.types.size() == 1 &&
        result.ok()) {
        add_issue(result,
                  {"E0802", "the C declaration allowlist matched no declarations", {}, true});
    } else if (result.ok()) {
        allow.diagnose_unmatched(result);
    }
    std::stable_sort(result.declarations.begin(), result.declarations.end(),
                     [](const auto& a, const auto& b) { return a.name < b.name; });
    return result;
}
} // namespace yugo::c_bindings
