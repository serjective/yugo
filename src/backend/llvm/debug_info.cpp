#include "debug_info.h"
#include "yugo/runtime.h"
#include <filesystem>
#include <llvm/BinaryFormat/Dwarf.h>

namespace yugo::llvm_backend {
namespace {
std::string producer() {
    return "yugoc 0.1.0 (MIR 1) debuginfo=" + std::to_string(debug_info_version);
}
} // namespace
DebugEmitter::DebugEmitter(llvm::Module& module, const mir::Module& source, const Sources& sources,
                           mir::LayoutTable& layouts, DebugInfoLevel level, bool optimized,
                           FileId root)
    : module_(module), source_(source), sources_(sources), layouts_(layouts), level_(level),
      optimized_(optimized), builder_(module), types_(source.types.size()),
      described_(source.types.size()), subprograms_(source.functions.size()) {
    auto unit_file = root ? file(root) : builder_.createFile("<unknown>", "");
    unit_ = builder_.createCompileUnit(
        llvm::DISourceLanguageName(llvm::dwarf::DW_LANG_C11), unit_file, producer(), optimized_, "",
        0, "", full() ? llvm::DICompileUnit::FullDebug : llvm::DICompileUnit::LineTablesOnly);
    module_.addModuleFlag(llvm::Module::Warning, "Debug Info Version",
                          llvm::DEBUG_METADATA_VERSION);
    module_.addModuleFlag(llvm::Module::Max, "Dwarf Version", 5);
}
llvm::DIFile* DebugEmitter::file(FileId id) {
    if (auto found = files_.find(id.value); found != files_.end()) {
        return found->second;
    }
    // Apple debug maps omit objects without a compilation directory, so resolve
    // relative source names before applying the path map.
    std::filesystem::path path(sources_.file(id).name);
    std::error_code ec;
    if (!path.is_absolute()) {
        path = std::filesystem::current_path(ec) / path;
    }
    std::filesystem::path mapped(ec ? std::string() : sources_.output_paths().apply(path.string()));
    auto result = builder_.createFile(ec ? path.filename().string() : mapped.filename().string(),
                                      mapped.parent_path().string());
    files_.emplace(id.value, result);
    return result;
}
SourcePosition DebugEmitter::position(SourceSpan span) {
    if (!span.file) {
        return {0, 0};
    }
    auto key = uint64_t(span.file.value) << 32 | span.begin;
    if (auto found = positions_.find(key); found != positions_.end()) {
        return found->second;
    }
    auto result = sources_.position(span);
    positions_.emplace(key, result);
    return result;
}
std::vector<std::string> DebugEmitter::qualified(std::string_view name) {
    std::vector<std::string> parts;
    int depth = 0;
    size_t start = 0;
    for (size_t i = 0; i < name.size(); ++i) {
        char c = name[i];
        if (c == '<' || c == '(' || c == '[') {
            ++depth;
        } else if (c == '>' || c == ')' || c == ']') {
            depth = std::max(0, depth - 1);
        } else if (c == '.' && depth == 0 && i > start) {
            parts.emplace_back(name.substr(start, i - start));
            start = i + 1;
        }
    }
    parts.emplace_back(name.substr(start));
    return parts;
}
llvm::DIScope* DebugEmitter::namespace_for(const std::vector<std::string>& path) {
    if (path.empty()) {
        return unit_;
    }
    if (auto found = namespaces_.find(path); found != namespaces_.end()) {
        return found->second;
    }
    std::vector<std::string> parent(path.begin(), path.end() - 1);
    auto result = builder_.createNameSpace(namespace_for(parent), path.back(), false);
    namespaces_.emplace(path, result);
    return result;
}
void DebugEmitter::describe(mir::FunctionId id, llvm::Function* target) {
    const auto& function = source_.functions[id.value];
    if (function.artificial || function.external || function.blocks.empty() ||
        !function.span.file || function.dynamic_interface) {
        return;
    }
    auto parts = qualified(function.name);
    auto base = parts.back();
    parts.pop_back();
    auto scope = namespace_for(parts);
    llvm::SmallVector<llvm::Metadata*, 8> signature;
    if (full() && !function.coroutine) {
        signature.push_back(type(function.result));
        for (const auto& parameter : function.parameters) {
            signature.push_back(type(parameter.type));
        }
    }
    auto routine = builder_.createSubroutineType(builder_.getOrCreateTypeArray(signature));
    auto line = position(function.span).line;
    auto flags = llvm::DISubprogram::SPFlagDefinition;
    if (optimized_) {
        flags |= llvm::DISubprogram::SPFlagOptimized;
    }
    if (target->hasLocalLinkage()) {
        flags |= llvm::DISubprogram::SPFlagLocalToUnit;
    }
    // No linkage name: debuggers then display the qualified source name (Main::main)
    // rather than the internal symbol; the symbol table still maps the address.
    auto subprogram = builder_.createFunction(scope, base, "", file(function.span.file), line,
                                              routine, line, llvm::DINode::FlagPrototyped, flags);
    target->setSubprogram(subprogram);
    subprograms_[id.value] = subprogram;
}
llvm::DebugLoc DebugEmitter::artificial(llvm::Function* target) {
    auto subprogram = target->getSubprogram();
    if (!subprogram) {
        auto routine = builder_.createSubroutineType(builder_.getOrCreateTypeArray({}));
        subprogram = builder_.createFunction(
            unit_->getFile(), target->getName(), "", unit_->getFile(), 0, routine, 0,
            llvm::DINode::FlagArtificial | llvm::DINode::FlagPrototyped,
            llvm::DISubprogram::SPFlagDefinition |
                (target->hasLocalLinkage() ? llvm::DISubprogram::SPFlagLocalToUnit
                                           : llvm::DISubprogram::SPFlagZero) |
                (optimized_ ? llvm::DISubprogram::SPFlagOptimized
                            : llvm::DISubprogram::SPFlagZero));
        target->setSubprogram(subprogram);
        builder_.finalizeSubprogram(subprogram);
    }
    return llvm::DILocation::get(module_.getContext(), 0, 0, subprogram);
}
bool DebugEmitter::begin(mir::FunctionId id) {
    function_ = &source_.functions[id.value];
    subprogram_ = subprograms_[id.value];
    scopes_.assign(function_->scopes.size(), nullptr);
    return subprogram_ != nullptr;
}
void DebugEmitter::end() {
    if (subprogram_) {
        builder_.finalizeSubprogram(subprogram_);
    }
    function_ = nullptr;
    subprogram_ = nullptr;
    scopes_.clear();
}
llvm::DIScope* DebugEmitter::scope(mir::ScopeId id) {
    if (!full() || id.value <= 1 || id.value >= scopes_.size()) {
        return subprogram_;
    }
    if (!scopes_[id.value]) {
        const auto& info = function_->scopes[id.value];
        auto parent = scope(info.parent);
        auto span = info.span.file ? info.span : function_->span;
        auto where = position(span);
        scopes_[id.value] =
            builder_.createLexicalBlock(parent, file(span.file), where.line, where.column);
    }
    return scopes_[id.value];
}
llvm::DebugLoc DebugEmitter::location(mir::ScopeId scope_id, SourceSpan span) {
    if (!subprogram_) {
        return {};
    }
    auto& context = module_.getContext();
    if (!span.file) {
        return llvm::DILocation::get(context, 0, 0, subprogram_);
    }
    llvm::DIScope* where = scope(scope_id);
    // Code expanded from another file keeps that file's line numbers.
    if (span.file != function_->span.file) {
        where = builder_.createLexicalBlockFile(where, file(span.file));
    }
    auto at = position(span);
    return llvm::DILocation::get(context, at.line, at.column, where);
}
llvm::DILocalVariable* DebugEmitter::variable(mir::LocalId id, bool live) {
    const auto& local = function_->locals[id.value];
    auto where = scope(local.scope);
    auto span = local.span.file ? local.span : function_->span;
    auto at = position(span);
    auto name = live ? local.name + ".live" : local.name;
    auto flags = live || local.origin == mir::LocalOrigin::Synthesized
                     ? llvm::DINode::FlagArtificial
                     : llvm::DINode::FlagZero;
    auto kind = live ? basic("Bool", 8, llvm::dwarf::DW_ATE_boolean) : type(local.type);
    if (!live && local.parameter && !function_->coroutine) {
        return builder_.createParameterVariable(subprogram_, name, id.value, file(span.file),
                                                at.line, kind, true, flags);
    }
    return builder_.createAutoVariable(where, name, file(span.file), at.line, kind, true, flags);
}
void DebugEmitter::declare(mir::LocalId local, llvm::Value* storage,
                           llvm::ArrayRef<uint64_t> expression, llvm::BasicBlock* block) {
    if (!full() || !subprogram_) {
        return;
    }
    auto info = variable(local, false);
    auto at = llvm::DILocation::get(module_.getContext(), info->getLine(), 0, info->getScope());
    builder_.insertDeclare(storage, info, builder_.createExpression(expression), at, block);
}
void DebugEmitter::declare_live(mir::LocalId local, llvm::Value* storage,
                                llvm::ArrayRef<uint64_t> expression, llvm::BasicBlock* block) {
    if (!full() || !subprogram_ || function_->locals[local.value].name.empty()) {
        return;
    }
    auto info = variable(local, true);
    auto at = llvm::DILocation::get(module_.getContext(), info->getLine(), 0, info->getScope());
    builder_.insertDeclare(storage, info, builder_.createExpression(expression), at, block);
}
void DebugEmitter::describe_global(mir::GlobalId id, llvm::GlobalVariable* storage) {
    if (!full()) {
        return;
    }
    const auto& global = source_.globals[id.value];
    auto parts = qualified(global.name);
    auto base = parts.back();
    parts.pop_back();
    auto span = global.span.file ? global.span : SourceSpan{};
    auto where = span.file ? file(span.file) : unit_->getFile();
    auto expression = builder_.createGlobalVariableExpression(
        namespace_for(parts), base, storage->getName(), where, position(span).line,
        type(global.type), !global.exported);
    storage->addDebugInfo(expression);
}
void DebugEmitter::finalize() {
    builder_.finalize();
}

// Scalars are typedefs with Yugo names over C base types, so debuggers display
// `i64`/`Bool`/`Char` while their expression evaluators still know the arithmetic.
llvm::DIType* DebugEmitter::basic(std::string_view name, uint64_t bits, unsigned encoding) {
    auto key = std::string(name);
    if (auto found = basics_.find(key); found != basics_.end()) {
        return found->second;
    }
    std::string c_name;
    switch (encoding) {
    case llvm::dwarf::DW_ATE_boolean:
        c_name = "_Bool";
        break;
    case llvm::dwarf::DW_ATE_UTF:
        c_name = "char32_t";
        break;
    case llvm::dwarf::DW_ATE_float:
        c_name = bits == 16 ? "_Float16" : bits == 32 ? "float" : "double";
        break;
    default: {
        bool is_signed = encoding == llvm::dwarf::DW_ATE_signed;
        auto width = bits == 8 ? "char" : bits == 16 ? "short" : bits == 32 ? "int" : "long long";
        c_name = std::string(is_signed ? (bits == 8 ? "signed " : "") : "unsigned ") + width;
        break;
    }
    }
    auto base = builder_.createBasicType(c_name, bits, encoding);
    auto result = builder_.createTypedef(base, name, unit_->getFile(), 0, unit_);
    basics_.emplace(key, result);
    return result;
}
llvm::DIType* DebugEmitter::pointer_to(llvm::DIType* element) {
    return builder_.createPointerType(element, source_.target.layout.data_pointer.bits);
}
llvm::DIDerivedType* DebugEmitter::member(llvm::DIScope* scope, std::string_view name,
                                          llvm::DIType* type, uint64_t offset_bytes,
                                          uint64_t size_bytes, uint32_t align_bytes,
                                          llvm::DINode::DIFlags flags) {
    return builder_.createMemberType(scope, name, unit_->getFile(), 0, size_bytes * 8,
                                     align_bytes * 8, offset_bytes * 8, flags, type);
}
llvm::DIType* DebugEmitter::type(mir::TypeId id) {
    if (!source_.types.valid(id)) {
        return nullptr;
    }
    if (described_[id.value]) {
        return types_[id.value];
    }
    described_[id.value] = true;
    ++depth_;
    types_[id.value].reset(describe_type(id));
    --depth_;
    // Composite members are filled only at the outermost request, after every
    // composite on the path has a placeholder; recursive types then resolve.
    while (depth_ == 0 && !pending_.empty()) {
        auto next = pending_.back();
        pending_.pop_back();
        ++depth_;
        complete(next);
        --depth_;
    }
    return types_[id.value];
}
llvm::DICompositeType* DebugEmitter::placeholder(unsigned tag, std::string_view name,
                                                 llvm::DIScope* scope, uint64_t size,
                                                 uint32_t align) {
    return builder_.createReplaceableCompositeType(tag, name, scope, unit_->getFile(), 0, 0,
                                                   size * 8, align * 8, llvm::DINode::FlagZero);
}
llvm::DIType* DebugEmitter::describe_type(mir::TypeId id) {
    const auto& types = source_.types;
    const auto& info = types[id];
    auto layout = layouts_.layout(id);
    auto size = layout ? layout->size : 0;
    auto align = layout ? layout->alignment : 1;
    auto parts = qualified(info.name);
    auto base = parts.back();
    parts.pop_back();
    auto scope = namespace_for(parts);
    auto count_bits = source_.target.layout.integers.size_bits;
    auto count_type =
        basic("i" + std::to_string(count_bits), count_bits, llvm::dwarf::DW_ATE_signed);
    auto untyped = pointer_to(nullptr);
    auto defer = [&](unsigned tag) {
        auto result = placeholder(tag, base, scope, size, align);
        pending_.push_back({id, result});
        return result;
    };
    auto pair = [&](llvm::DIType* first, std::string_view first_name, llvm::DIType* second,
                    std::string_view second_name) {
        const auto& target = source_.target.layout;
        bool length = info.kind == mir::TypeKind::String || info.kind == mir::TypeKind::Span;
        return this->pair(base, scope, size, align, first, first_name, second, second_name,
                          length ? target.integer(target.integers.size_bits)
                                 : target.data_pointer.storage(),
                          length ? target.span_count_offset() : target.data_pointer.storage().size);
    };
    switch (info.kind) {
    case mir::TypeKind::Never:
    case mir::TypeKind::Void:
    case mir::TypeKind::Error:
        return nullptr;
    case mir::TypeKind::Bool:
        return basic("Bool", 8, llvm::dwarf::DW_ATE_boolean);
    case mir::TypeKind::Char:
        return basic("Char", 32, llvm::dwarf::DW_ATE_UTF);
    case mir::TypeKind::Integer: {
        auto scalar = types.numeric(id);
        return basic(info.name, scalar.bits,
                     scalar.is_signed ? llvm::dwarf::DW_ATE_signed : llvm::dwarf::DW_ATE_unsigned);
    }
    case mir::TypeKind::Float:
        // LLDB treats every 2-byte DW_ATE_float as binary16; display bf16 bits to avoid a false
        // value.
        if (types.numeric(id).bits == 16 && types.numeric(id).precision == 8) {
            return basic(info.name, 16, llvm::dwarf::DW_ATE_unsigned);
        }
        return basic(info.name, types.numeric(id).bits, llvm::dwarf::DW_ATE_float);
    case mir::TypeKind::String:
        return pair(pointer_to(basic("u8", 8, llvm::dwarf::DW_ATE_unsigned)), "data", count_type,
                    "count");
    case mir::TypeKind::Span:
        return pair(pointer_to(type(types.span(id).element)), "data", count_type, "count");
    case mir::TypeKind::Dynamic:
        return pair(untyped, "data", untyped, "witness");
    case mir::TypeKind::Reference:
    case mir::TypeKind::Pointer: {
        auto element = types.pointer(id).element;
        if (types.dynamic_payload(id)) {
            return pair(untyped, "data", untyped, "witness");
        }
        auto target = pointer_to(type(element));
        return info.kind == mir::TypeKind::Reference
                   ? builder_.createTypedef(target, base, unit_->getFile(), 0, scope)
                   : target;
    }
    case mir::TypeKind::Function:
        return builder_.createTypedef(
            builder_.createPointerType(
                builder_.createSubroutineType(builder_.getOrCreateTypeArray({})),
                source_.target.layout.function_pointer.bits),
            base, unit_->getFile(), 0, scope);
    case mir::TypeKind::Owner: {
        if (types.dynamic_payload(id)) {
            return pair(untyped, "control", untyped, "witness");
        }
        auto control = owner_control(types.owner(id).kind, types.owner(id).element);
        return builder_.createTypedef(control ? pointer_to(control) : untyped, base,
                                      unit_->getFile(), 0, scope);
    }
    case mir::TypeKind::Guard: {
        auto guard = types.guard(id);
        llvm::DIType* target = untyped;
        if (!cfg::pinning_guard(guard.kind)) {
            if (auto control = owner_control(cfg::guard_owner(guard.kind), guard.element)) {
                target = pointer_to(control);
            }
        }
        return builder_.createTypedef(target, base, unit_->getFile(), 0, scope);
    }
    case mir::TypeKind::ManualStorage:
        return builder_.createTypedef(type(types.manual_storage(id).element), base,
                                      unit_->getFile(), 0, scope);
    case mir::TypeKind::Cell:
        return builder_.createTypedef(type(types.cell(id).element), base, unit_->getFile(), 0,
                                      scope);
    case mir::TypeKind::Array: {
        auto array = types.array(id);
        auto subscripts =
            builder_.getOrCreateArray({builder_.getOrCreateSubrange(0, int64_t(array.count))});
        return builder_.createArrayType(size * 8, align * 8, type(array.element), subscripts);
    }
    case mir::TypeKind::Enum: {
        const auto& enumeration = types.enumeration(id);
        if (enumeration.representation) {
            return case_type(id, base, scope);
        }
        bool payloads = std::any_of(enumeration.variants.begin(), enumeration.variants.end(),
                                    [&](const auto& variant) {
                                        return variant.payload != mir::builtin(mir::Builtin::Void);
                                    });
        if (!payloads) {
            return case_type(id, base, scope);
        }
        return defer(llvm::dwarf::DW_TAG_structure_type);
    }
    case mir::TypeKind::Record:
    case mir::TypeKind::Tuple:
        return defer(types.record(id).union_layout ? llvm::dwarf::DW_TAG_union_type
                                                   : llvm::dwarf::DW_TAG_structure_type);
    case mir::TypeKind::Coroutine:
        if (!types.coroutine(id).laid_out) {
            return untyped;
        }
        return defer(llvm::dwarf::DW_TAG_structure_type);
    }
    return nullptr;
}
llvm::DIType* DebugEmitter::pair(std::string_view name, llvm::DIScope* scope, uint64_t size,
                                 uint32_t align, llvm::DIType* first, std::string_view first_name,
                                 llvm::DIType* second, std::string_view second_name,
                                 TypeLayout second_layout, uint64_t second_offset) {
    auto pointer = source_.target.layout.data_pointer.storage();
    auto temporary = placeholder(llvm::dwarf::DW_TAG_structure_type, name, scope, size, align);
    auto elements = builder_.getOrCreateArray(
        {member(temporary, first_name, first, 0, pointer.size, pointer.alignment),
         member(temporary, second_name, second, second_offset, second_layout.size,
                second_layout.alignment)});
    auto real = builder_.createStructType(scope, name, unit_->getFile(), 0, size * 8, align * 8,
                                          llvm::DINode::FlagZero, nullptr, elements);
    return builder_.replaceTemporary(llvm::TempDIType(temporary), real);
}
llvm::DIType* DebugEmitter::case_type(mir::TypeId id, std::string_view base, llvm::DIScope* scope) {
    llvm::SmallVector<llvm::Metadata*, 8> cases;
    const auto& enumeration = source_.types.enumeration(id);
    if (auto representation = enumeration.representation) {
        auto scalar = source_.types.numeric(representation);
        for (size_t i = 0; i < enumeration.variants.size(); ++i) {
            auto value = enumeration.raw_values[i];
            if (scalar.is_signed && scalar.bits < 64 && (value >> (scalar.bits - 1)) & 1) {
                value |= ~uint64_t{0} << scalar.bits;
            }
            cases.push_back(
                builder_.createEnumerator(enumeration.variants[i].name, value, !scalar.is_signed));
        }
        return builder_.createEnumerationType(
            scope, base, unit_->getFile(), 0, scalar.bits, scalar.bits,
            builder_.getOrCreateArray(cases),
            basic(source_.types[representation].name, scalar.bits,
                  scalar.is_signed ? llvm::dwarf::DW_ATE_signed : llvm::dwarf::DW_ATE_unsigned));
    }
    for (size_t i = 0; i < enumeration.variants.size(); ++i) {
        cases.push_back(builder_.createEnumerator(enumeration.variants[i].name, uint64_t(i), true));
    }
    return builder_.createEnumerationType(scope, base, unit_->getFile(), 0, 32, 32,
                                          builder_.getOrCreateArray(cases),
                                          basic("u32", 32, llvm::dwarf::DW_ATE_unsigned));
}
llvm::DIType* DebugEmitter::owner_control(mir::OwnerKind kind, mir::TypeId element) {
    const auto& types = source_.types;
    std::string family;
    uint64_t size = 0;
    uint32_t alignment = YUGO_CONTROL_ALIGNMENT;
    switch (kind) {
    case mir::OwnerKind::Shared:
    case mir::OwnerKind::Weak:
    case mir::OwnerKind::AtomicShared:
    case mir::OwnerKind::AtomicWeak:
    case mir::OwnerKind::Unique:
        family = kind == mir::OwnerKind::Unique ? "Unique" : "Shared";
        size = YUGO_SHARED_CONTROL_SIZE;
        if (auto payload = layouts_.layout(element)) {
            size = yugo_owner_payload_offset(payload->alignment) + payload->size;
            alignment = std::max<uint32_t>(alignment, payload->alignment);
        }
        break;
    case mir::OwnerKind::Storage:
        family = "Storage";
        size = YUGO_STORAGE_CONTROL_SIZE;
        if (auto payload = layouts_.layout(element)) {
            size = yugo_storage_data_offset(payload->alignment);
            alignment = std::max<uint32_t>(16, payload->alignment);
        }
        break;
    case mir::OwnerKind::Kutu:
        family = "Kutu";
        size = YUGO_GUARDED_CONTROL_SIZE;
        break;
    case mir::OwnerKind::Mutex:
        family = "Mutex";
        size = YUGO_GUARDED_CONTROL_SIZE;
        break;
    case mir::OwnerKind::Allocator:
    case mir::OwnerKind::Arena:
    case mir::OwnerKind::Thread:
        return nullptr;
    }
    auto name = family + "Control<" + types[element].name + ">";
    if (auto found = controls_.find(name); found != controls_.end()) {
        return found->second;
    }
    auto result = placeholder(llvm::dwarf::DW_TAG_structure_type, name, namespace_for({"yugo"}),
                              size, alignment);
    controls_.emplace(name, result);
    pending_.push_back({element, result, true, kind});
    return result;
}
void DebugEmitter::complete(const Pending& pending) {
    const auto& types = source_.types;
    auto composite = pending.placeholder;
    auto id = pending.type;
    llvm::SmallVector<llvm::Metadata*, 16> members;
    auto word = source_.target.layout.data_pointer.bits / 8;
    auto u64 = basic("u64", 64, llvm::dwarf::DW_ATE_unsigned);
    auto i64 = basic("i64", 64, llvm::dwarf::DW_ATE_signed);
    auto untyped = pointer_to(nullptr);
    auto sized = [&](mir::TypeId member_type) {
        auto layout = layouts_.layout(member_type);
        return layout ? *layout : mir::Layout{0, 1};
    };
    auto name = composite->getName();
    auto scope = composite->getScope();
    auto size = composite->getSizeInBits();
    auto align = composite->getAlignInBits();
    llvm::DICompositeType* real = nullptr;
    if (pending.control) {
        struct {
            mir::OwnerKind kind;
            mir::TypeId element;
        } data{pending.kind, id};
        bool counted = cfg::shared_family(data.kind) || cfg::weak_family(data.kind);
        if (counted || data.kind == mir::OwnerKind::Unique) {
            // A Unique's counts are always 1; only a Shared's are shown.
            if (counted) {
                auto u32 = basic("u32", 32, llvm::dwarf::DW_ATE_unsigned);
                members.push_back(
                    member(composite, "strong", u32, YUGO_SHARED_STRONG_OFFSET, 4, 4));
                members.push_back(member(composite, "weak", u32, YUGO_SHARED_WEAK_OFFSET, 4, 4));
            }
            members.push_back(
                member(composite, "allocator", untyped, YUGO_OWNER_ALLOCATOR_OFFSET, word, word));
            if (auto payload = layouts_.layout(data.element)) {
                members.push_back(member(composite, "value", type(data.element),
                                         yugo_owner_payload_offset(payload->alignment),
                                         payload->size, payload->alignment));
            }
        } else if (data.kind != mir::OwnerKind::Storage) {
            members.push_back(member(composite, "data", pointer_to(type(data.element)),
                                     YUGO_PAYLOAD_DATA_OFFSET, word, word));
        }
        if (data.kind == mir::OwnerKind::Storage) {
            members.push_back(
                member(composite, "allocator", untyped, YUGO_STORAGE_ALLOCATOR_OFFSET, word, word));
            members.push_back(member(composite, "count", u64, YUGO_STORAGE_COUNT_OFFSET, 8, 8));
            members.push_back(
                member(composite, "capacity", u64, YUGO_STORAGE_CAPACITY_OFFSET, 8, 8));
            members.push_back(member(composite, "begin", u64, YUGO_STORAGE_BEGIN_OFFSET, 8, 8));
            if (auto payload = layouts_.layout(data.element)) {
                auto subrange = builder_.getOrCreateSubrange(0, int64_t{0});
                auto tail = builder_.createArrayType(0, payload->alignment * 8, type(data.element),
                                                     builder_.getOrCreateArray({subrange}));
                members.push_back(member(composite, "elements", tail,
                                         yugo_storage_data_offset(payload->alignment), 0,
                                         payload->alignment, llvm::DINode::FlagArtificial));
            }
        }
        if (data.kind == mir::OwnerKind::Kutu) {
            members.push_back(member(composite, "borrows", i64, YUGO_KUTU_BORROWS_OFFSET, 8, 8));
        }
        if (data.kind == mir::OwnerKind::Mutex) {
            members.push_back(
                member(composite, "lock", untyped, YUGO_GUARDED_CONTROL_SIZE - word, word, word));
        }
        real = builder_.createStructType(scope, name, unit_->getFile(), 0, size, align,
                                         llvm::DINode::FlagZero, nullptr,
                                         builder_.getOrCreateArray(members));
    } else if (types[id].kind == mir::TypeKind::Record || types[id].kind == mir::TypeKind::Tuple) {
        const auto& record = types.record(id);
        const auto& offsets = layouts_.field_offsets(id);
        llvm::DIFile* where = unit_->getFile();
        unsigned line = 0;
        if (!record.fields.empty() && record.fields[0].span.file) {
            where = file(record.fields[0].span.file);
            line = position(record.fields[0].span).line;
        }
        for (size_t i = 0; i < record.fields.size() && i < offsets.size(); ++i) {
            const auto& field = record.fields[i];
            auto label = types[id].kind == mir::TypeKind::Tuple || field.name.empty() ||
                                 std::isdigit(static_cast<unsigned char>(field.name[0]))
                             ? "_" + field.name
                             : field.name;
            auto layout = sized(field.type);
            if (field.c_layout.bitfield) {
                members.push_back(builder_.createBitFieldMemberType(
                    composite, label, where, line, field.c_layout.bit_width,
                    offsets[i] * 8 + field.c_layout.bit_offset, offsets[i] * 8,
                    llvm::DINode::FlagZero, type(field.type)));
            } else {
                members.push_back(
                    member(composite, label, type(field.type), offsets[i], layout.size,
                           std::min<uint32_t>(layout.alignment, record.c_layout.explicit_layout
                                                                    ? record.c_layout.alignment
                                                                    : layout.alignment)));
            }
        }
        auto elements = builder_.getOrCreateArray(members);
        real = record.union_layout
                   ? builder_.createUnionType(scope, name, where, line, size, align,
                                              llvm::DINode::FlagZero, elements)
                   : builder_.createStructType(scope, name, where, line, size, align,
                                               llvm::DINode::FlagZero, nullptr, elements);
    } else if (auto shape = layouts_.enum_shape(id);
               shape && shape->kind == cfg::EnumShape::Kind::Niche) {
        const auto& enumeration = types.enumeration(id);
        auto pointer = source_.target.layout.data_pointer.storage();
        auto empty = builder_.createEnumerator(enumeration.variants[shape->empty].name, 0, true);
        auto cases = builder_.createEnumerationType(
            scope, (name + ".Case").str(), unit_->getFile(), 0, pointer.size * 8,
            pointer.alignment * 8, builder_.getOrCreateArray({empty}),
            basic("u64", pointer.size * 8, llvm::dwarf::DW_ATE_unsigned));
        auto niche = builder_.createStructType(
            scope, (name + ".Niche").str(), unit_->getFile(), 0, size, align,
            llvm::DINode::FlagArtificial, nullptr,
            builder_.getOrCreateArray({builder_.createMemberType(
                scope, "value", unit_->getFile(), 0, pointer.size * 8, pointer.alignment * 8,
                shape->niche_offset * 8, llvm::DINode::FlagZero, cases)}));
        members.push_back(member(composite, "tag", niche, 0, size / 8, align / 8));
        for (const auto& variant : enumeration.variants) {
            if (variant.payload == mir::builtin(mir::Builtin::Void)) {
                continue;
            }
            auto layout = sized(variant.payload);
            members.push_back(member(composite, variant.name, type(variant.payload), 0, layout.size,
                                     layout.alignment));
        }
        real = builder_.createUnionType(scope, name, unit_->getFile(), 0, size, align,
                                        llvm::DINode::FlagZero, builder_.getOrCreateArray(members));
    } else if (types[id].kind == mir::TypeKind::Enum) {
        const auto& enumeration = types.enumeration(id);
        auto tag = case_type(id, (name + ".Case").str(), scope);
        members.push_back(member(composite, "tag", tag, 0, 4, 4));
        auto payload = types.payload_layout(id, source_.target).value_or(mir::Layout{0, 1});
        llvm::SmallVector<llvm::Metadata*, 8> variants;
        for (const auto& variant : enumeration.variants) {
            if (variant.payload == mir::builtin(mir::Builtin::Void)) {
                continue;
            }
            auto layout = sized(variant.payload);
            variants.push_back(member(composite, variant.name, type(variant.payload), 0,
                                      layout.size, layout.alignment));
        }
        auto cases = builder_.createUnionType(composite, "", unit_->getFile(), 0, payload.size * 8,
                                              payload.alignment * 8, llvm::DINode::FlagZero,
                                              builder_.getOrCreateArray(variants));
        auto shape = layouts_.enum_shape(id);
        members.push_back(member(composite, "payload", cases, shape ? shape->payload_offset : 4,
                                 payload.size, payload.alignment));
        real = builder_.createStructType(scope, name, unit_->getFile(), 0, size, align,
                                         llvm::DINode::FlagZero, nullptr,
                                         builder_.getOrCreateArray(members));
    } else {
        const auto& frame = types.coroutine(id);
        const auto& body = source_.functions[frame.body.value];
        members.push_back(
            member(composite, "state", basic("u32", 32, llvm::dwarf::DW_ATE_unsigned), 0, 4, 4));
        if (body.coroutine) {
            const auto& resident = body.coroutine->resident;
            for (size_t k = 0; k < resident.size() && k + 1 < frame.slots.size(); ++k) {
                const auto& local = body.locals[resident[k].value];
                auto label =
                    local.name.empty() ? "_" + std::to_string(resident[k].value) : local.name;
                bool view = local.convention != mir::Convention::Owned &&
                            types[local.type].kind != mir::TypeKind::Dynamic;
                auto layout = view ? mir::Layout{word, word} : sized(local.type);
                auto kind = view ? pointer_to(type(local.type)) : type(local.type);
                members.push_back(member(composite, label, kind, frame.slots[k + 1], layout.size,
                                         layout.alignment));
                if (k < frame.flags.size()) {
                    members.push_back(member(composite, label + ".live",
                                             basic("Bool", 8, llvm::dwarf::DW_ATE_boolean),
                                             frame.flags[k], 1, 1, llvm::DINode::FlagArtificial));
                }
            }
        }
        real = builder_.createStructType(scope, name, unit_->getFile(), 0, size, align,
                                         llvm::DINode::FlagZero, nullptr,
                                         builder_.getOrCreateArray(members));
    }
    auto resolved = builder_.replaceTemporary(llvm::TempDIType(composite), real);
    if (!pending.control) {
        types_[id.value].reset(resolved);
    }
}
} // namespace yugo::llvm_backend
