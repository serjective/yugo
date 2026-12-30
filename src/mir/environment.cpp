#include "wasm.h"
#include "yugo/cfg/raw.h"
#include "yugo/mir.h"
#include <algorithm>
#include <array>
#include <bit>
#include <map>
#include <span>
#include <tuple>

namespace yugo::mir {
using cfg::RawOp;
namespace {
struct FeatureInfo {
    std::string_view explanation, help;
};
constexpr FeatureInfo feature_table[] = {
#define YUGO_RUNTIME_FEATURE(id, explanation, help) {explanation, help},
#include "yugo/runtime_features.def"
#undef YUGO_RUNTIME_FEATURE
};
static_assert(static_cast<unsigned>(RawOp::LoadLe) == 210,
              "classify new raw operations in raw_feature");
std::optional<RuntimeFeature> raw_feature(RawOp op) {
    if (cfg::raw_gpu_host(op)) {
        return RuntimeFeature::Gpu;
    }
    switch (op) {
    case RawOp::SystemAllocate:
    case RawOp::SystemDeallocate:
    case RawOp::AllocatorBorrow:
    case RawOp::AllocatorAllocate:
    case RawOp::AllocatorDeallocate:
        return RuntimeFeature::Allocation;
    case RawOp::CollectionRandomWord:
        return RuntimeFeature::Entropy;
    case RawOp::ContextSlot:
    case RawOp::ContextClaimed:
        return RuntimeFeature::Context;
    case RawOp::ConsoleWrite:
        return RuntimeFeature::Console;
    case RawOp::AtomicWait:
    case RawOp::AtomicWake:
    case RawOp::ThreadYield:
    case RawOp::AvailableParallelism:
        return RuntimeFeature::Threads;
    case RawOp::MonotonicNanoseconds:
        return RuntimeFeature::Clock;
    case RawOp::CpuSupports:
        return RuntimeFeature::CpuQuery;
    case RawOp::IsUtf8:
    case RawOp::LoadBe:
    case RawOp::LoadLe:
    case RawOp::CountUtf8Leads:
        return std::nullopt; // Read-only byte processing uses no runtime service.
    default:
        return std::nullopt;
    }
}
RuntimeFeature owner_feature(OwnerKind kind) {
    switch (kind) {
    case OwnerKind::Shared:
    case OwnerKind::Unique:
    case OwnerKind::Weak:
    case OwnerKind::AtomicShared:
    case OwnerKind::AtomicWeak:
    case OwnerKind::Kutu:
        return RuntimeFeature::Owners;
    case OwnerKind::Allocator:
    case OwnerKind::Arena:
        return RuntimeFeature::Allocation;
    case OwnerKind::Storage:
        return RuntimeFeature::Collections;
    case OwnerKind::Mutex:
    case OwnerKind::Thread:
        return RuntimeFeature::Threads;
    }
    return RuntimeFeature::Owners;
}
RuntimeFeature guard_feature(GuardKind kind) {
    switch (kind) {
    case GuardKind::KutuRead:
    case GuardKind::KutuWrite:
        return RuntimeFeature::Owners;
    case GuardKind::Mutex:
    case GuardKind::ScopedThread:
        return RuntimeFeature::Threads;
    case GuardKind::GpuPending:
        return RuntimeFeature::Gpu;
    }
    return RuntimeFeature::Threads;
}
// With an all-or-nothing runtime, reaching an owner is sufficient to diagnose it.
// A partial runtime must additionally cover every capability in its payload.
template <class Visit>
void runtime_components(const Types& types, TypeId type, bool include_payloads,
                        RuntimeCapabilities& found, Visit within) {
    switch (types[type].kind) {
    case TypeKind::Owner:
        found.insert(owner_feature(types.owner(type).kind));
        if (include_payloads) {
            within(types.owner(type).element);
        }
        break;
    case TypeKind::Guard:
        found.insert(guard_feature(types.guard(type).kind));
        if (include_payloads) {
            within(types.guard(type).element);
        }
        break;
    case TypeKind::Record:
    case TypeKind::Tuple:
        for (const auto& field : types.record(type).fields) {
            within(field.type);
        }
        break;
    case TypeKind::Enum:
        for (const auto& variant : types.enumeration(type).variants) {
            within(variant.payload);
        }
        break;
    case TypeKind::Array:
        within(types.array(type).element);
        break;
    case TypeKind::ManualStorage:
        within(types.manual_storage(type).element);
        break;
    case TypeKind::Cell:
        within(types.cell(type).element);
        break;
    // Views, pointers and function values hold no owner of their own; a borrowed owner was
    // created where it lives. Frames hold locals of their own body, classified there.
    case TypeKind::Error:
    case TypeKind::Void:
    case TypeKind::Bool:
    case TypeKind::Integer:
    case TypeKind::Float:
    case TypeKind::String:
    case TypeKind::Pointer:
    case TypeKind::Reference:
    case TypeKind::Function:
    case TypeKind::Span:
    case TypeKind::Char:
    case TypeKind::Dynamic:
    case TypeKind::Coroutine:
    case TypeKind::Never:
        break;
    }
}
bool runtime_symbol(std::string_view symbol) {
    return symbol.starts_with("_yugo_sys_") || symbol.starts_with("_yugo_rt_");
}
} // namespace

std::string_view runtime_feature_explanation(RuntimeFeature feature) {
    return feature_table[static_cast<unsigned>(feature)].explanation;
}
std::string_view runtime_feature_help(RuntimeFeature feature) {
    return feature_table[static_cast<unsigned>(feature)].help;
}

RuntimeFeatures::RuntimeFeatures(const Module& module)
    : module_(module), types_(module.types.size(), 0), fp_simd_(module.types.size(), 0) {}

std::optional<RuntimeFeature> RuntimeFeatures::of(TypeId type) {
    if (!module_.types.valid(type)) {
        return std::nullopt;
    }
    if (module_.types[type].kind == TypeKind::Guard) {
        return guard_feature(module_.types.guard(type).kind);
    }
    auto mask = required(type).bits;
    if (!mask) {
        return std::nullopt;
    }
    return static_cast<RuntimeFeature>(std::countr_zero(mask));
}

RuntimeCapabilities RuntimeFeatures::required(TypeId type) {
    if (!module_.types.valid(type) || type.value >= types_.size()) {
        return {};
    }
    // The payload of an owner can refer back to an enclosing record. Propagate
    // through the reverse graph to a fixed point for partial runtimes. Each
    // edge is processed at most once per capability, even with recursive types.
    if (module_.target.runtime_profile.external()) {
        if (!types_[0]) {
            types_[0] = 1;
            const auto& types = module_.types;
            std::vector<std::vector<uint32_t>> parents(types_.size());
            std::vector<uint32_t> work;
            for (uint32_t i = 1; i < types_.size(); ++i) {
                auto id = TypeId{i};
                auto child = [&](TypeId element) {
                    if (types.valid(element)) {
                        parents[element.value].push_back(i);
                    }
                };
                RuntimeCapabilities direct;
                runtime_components(types, id, true, direct, child);
                if (direct.bits) {
                    types_[i] = direct.bits;
                    work.push_back(i);
                }
            }
            while (!work.empty()) {
                auto i = work.back();
                work.pop_back();
                for (auto parent : parents[i]) {
                    if (types_[i] & ~types_[parent]) {
                        types_[parent] |= types_[i];
                        work.push_back(parent);
                    }
                }
            }
        }
        return {types_[type.value]};
    }
    return classify(type, 0);
}

RuntimeCapabilities RuntimeFeatures::classify(TypeId type, unsigned depth) {
    const auto& types = module_.types;
    if (!types.valid(type) || type.value >= types_.size() || depth > 64) {
        return {};
    }
    if (types_[type.value]) {
        return {types_[type.value] >> 1};
    }
    types_[type.value] = 1;
    RuntimeCapabilities found;
    auto within = [&](TypeId element) {
        if (!found.bits) {
            found = classify(element, depth + 1);
        }
    };
    runtime_components(types, type, false, found, within);
    types_[type.value] = 1 | (found.bits << 1);
    return found;
}

std::optional<RuntimeFeature> RuntimeFeatures::of(const Function& function, const Instruction& in) {
    switch (in.op) {
    case Op::Raw:
        return raw_feature(in.raw);
    case Op::FunctionAddress:
    case Op::Call:
        if (in.callee && in.callee.value < module_.functions.size()) {
            const auto& callee = module_.functions[in.callee.value];
            if (callee.external && runtime_symbol(callee.symbol)) {
                return RuntimeFeature::SystemServices;
            }
        }
        return std::nullopt;
    case Op::OwnerExtract:
    case Op::OwnerAllocate:
    case Op::OwnerDowngrade:
    case Op::OwnerUpgrade:
    case Op::OwnerShare:
    case Op::OwnerTakeUnique:
        return RuntimeFeature::Owners;
    case Op::SystemAllocator:
    case Op::AllocatorCreate:
    case Op::ArenaCreate:
    case Op::ArenaAllocator:
    case Op::ArenaReset:
        return RuntimeFeature::Allocation;
    case Op::StorageAllocate:
    case Op::StorageAllocateZeroed:
    case Op::StorageCount:
    case Op::StorageCapacity:
    case Op::StorageAllocator:
    case Op::StorageAppend:
    case Op::StoragePop:
    case Op::StoragePopFront:
    case Op::StorageMove:
    case Op::StorageTruncate:
    case Op::StorageAppendBytes:
    case Op::StorageExtendUninit:
    case Op::StorageSpan:
        return RuntimeFeature::Collections;
    case Op::GuardAcquire:
        if (in.result && in.result.value < function.locals.size()) {
            if (auto feature = of(function.locals[in.result.value].type)) {
                return feature;
            }
        }
        return RuntimeFeature::Threads;
    case Op::ThreadSpawn:
    case Op::ThreadJoin:
        return RuntimeFeature::Threads;
    case Op::GpuNative:
    case Op::GpuSubmit:
    case Op::GpuHandle:
    case Op::KernelReference:
        return RuntimeFeature::Gpu;
    case Op::Print:
        return RuntimeFeature::Console;
    case Op::CompileTimeQuery:
    case Op::GlobalInit:
    case Op::Constant:
    case Op::Load:
    case Op::Move:
    case Op::Store:
    case Op::Drop:
    case Op::Unary:
    case Op::Binary:
    case Op::LaneUnary:
    case Op::LaneBinary:
    case Op::Cast:
    case Op::IndirectCall:
    case Op::DynamicBorrow:
    case Op::DynamicErase:
    case Op::DynamicUpcast:
    case Op::DynamicCall:
    case Op::CallableConsume:
    case Op::SpanFromArray:
    case Op::SpanSplit:
    case Op::SpanReadOnly:
    case Op::SpanReborrow:
    case Op::SpanCount:
    case Op::Trap:
    case Op::Construct:
    case Op::ArrayRepeat:
    case Op::Variant:
    case Op::Tag:
    case Op::PlaceTag:
    case Op::ExtractPayload:
    case Op::Unpack:
    case Op::Address:
    case Op::Assert:
    case Op::CoroutinePoll:
    case Op::CoroutineContext:
    case Op::CoroutineInput:
    case Op::CoroutineYield:
    case Op::CoroutineRequest:
    case Op::Asm:
    case Op::OutAddress:
    case Op::OutCommit:
        return std::nullopt;
    }
    return std::nullopt;
}

EnvironmentReach environment_reach(const Module& module) {
    const auto& functions = module.functions;
    EnvironmentReach reach;
    reach.reached.assign(functions.size(), 0);
    reach.destructor.assign(functions.size(), 0);
    reach.parent.assign(functions.size(), 0);
    reach.call.assign(functions.size(), SourceSpan{});
    std::vector<uint32_t> work;
    auto enter = [&](FunctionId function, uint32_t parent, SourceSpan call,
                     bool destructor = false) {
        if (!function || function.value >= functions.size() || reach.reached[function.value] ||
            functions[function.value].gpu_entry) {
            return;
        }
        reach.reached[function.value] = 1;
        reach.destructor[function.value] = destructor;
        reach.parent[function.value] = parent;
        reach.call[function.value] = call;
        work.push_back(function.value);
    };
    std::vector<uint8_t> destructors_seen(module.types.size(), 0);
    auto destructors = [&](auto&& self, TypeId type, uint32_t function, SourceSpan span,
                           unsigned depth) -> void {
        if (!module.types.valid(type) || type.value >= destructors_seen.size() || depth > 64 ||
            destructors_seen[type.value]) {
            return;
        }
        destructors_seen[type.value] = 1;
        const auto& types = module.types;
        switch (types[type].kind) {
        case TypeKind::Record:
        case TypeKind::Tuple:
            enter(types.record(type).destructor, function, span, true);
            for (const auto& field : types.record(type).fields) {
                self(self, field.type, function, span, depth + 1);
            }
            break;
        case TypeKind::Enum:
            for (const auto& variant : types.enumeration(type).variants) {
                self(self, variant.payload, function, span, depth + 1);
            }
            break;
        case TypeKind::Owner:
            if (module.target.runtime_profile.external()) {
                self(self, types.owner(type).element, function, span, depth + 1);
            }
            break;
        case TypeKind::Array:
            self(self, types.array(type).element, function, span, depth + 1);
            break;
        default:
            break;
        }
    };
    // Runtime-free builds never call global initializers; stored function addresses remain roots.
    enter(module.main, 0, {});
    if (module.target.has_runtime()) {
        enter(module.initializer, 0, {});
    }
    for (const auto& test : module.tests) {
        enter(test.entry, 0, {});
    }
    for (uint32_t g = 1; g < module.statics.size(); ++g) {
        for (const auto& relocation : module.statics[g].relocations) {
            if (relocation.kind == Relocation::Kind::Function) {
                enter(FunctionId{relocation.target}, 0, {});
            }
        }
    }
    for (uint32_t f = 1; f < functions.size(); ++f) {
        if (functions[f].exported || functions[f].naked) {
            enter(FunctionId{f}, 0, {});
        }
    }
    while (!work.empty()) {
        auto function = work.back();
        work.pop_back();
        const auto& body = functions[function];
        for (size_t l = 1; l < body.locals.size(); ++l) {
            destructors(destructors, body.locals[l].type, function, body.locals[l].span, 0);
        }
        for (const auto& block : body.blocks) {
            for (const auto& in : block.instructions) {
                enter(in.callee, function, in.span);
                if (in.witness && in.witness.value < module.witnesses.size()) {
                    for (auto method : module.witnesses[in.witness.value].methods) {
                        enter(method, function, in.span);
                    }
                }
            }
        }
    }
    return reach;
}

namespace {
constexpr RuntimeFeature report_priority[] = {
    RuntimeFeature::ProgramEntry, RuntimeFeature::Tracing,        RuntimeFeature::Gpu,
    RuntimeFeature::Threads,      RuntimeFeature::Console,        RuntimeFeature::Clock,
    RuntimeFeature::Entropy,      RuntimeFeature::SystemServices, RuntimeFeature::CpuQuery,
    RuntimeFeature::Collections,  RuntimeFeature::Owners,         RuntimeFeature::Context,
    RuntimeFeature::Allocation,
};
static_assert(std::size(report_priority) == std::size(feature_table));
std::string plain_name(std::string_view name) {
    return std::string(name.substr(0, name.find('<')));
}
struct Site {
    uint32_t function = 0;
    SourceSpan span;
    bool value = false;
    std::string subject;
    uint32_t categories = 0;
    std::vector<std::vector<std::string>> paths;
};
class Reporter {
  public:
    Reporter(const Module& module, const EnvironmentReach& reach,
             const std::vector<bool>& standard_files, size_t categories, std::string root_word = {},
             bool every_site = false)
        : module_(module), reach_(reach), standard_files_(standard_files), categories_(categories),
          root_word_(std::move(root_word)), every_site_(every_site) {}
    void found(uint32_t function, SourceSpan span, unsigned category, std::string subject,
               bool value) {
        const auto& functions = module_.functions;
        std::vector<std::string> path;
        auto at = function;
        while (standard(at) && reach_.parent[at] && path.size() < 64) {
            path.push_back(plain_name(functions[at].name));
            span = reach_.call[at];
            value = reach_.destructor[at];
            at = reach_.parent[at];
        }
        if (!path.empty()) {
            subject = "'" + path.back() + "'";
        }
        auto key = std::tuple{at, span.file.value, span.begin, value,
                              every_site_ && path.empty() ? category : ~0u};
        auto [entry, added] = index_.try_emplace(key, sites_.size());
        if (added) {
            sites_.push_back({at, span, value, std::move(subject), 0, {}});
            sites_.back().paths.resize(categories_);
        }
        auto& site = sites_[entry->second];
        if (!(site.categories & (1u << category))) {
            site.categories |= 1u << category;
            std::reverse(path.begin(), path.end());
            site.paths[category] = std::move(path);
        }
    }
    void found_call(uint32_t function, SourceSpan span, unsigned category, std::string subject,
                    bool value, const std::vector<std::string>& path) {
        auto key = std::tuple{function, span.file.value, span.begin, value, ~0u};
        auto [entry, added] = index_.try_emplace(key, sites_.size());
        if (added) {
            sites_.push_back({function, span, value, std::move(subject), 0, {}});
            sites_.back().paths.resize(categories_);
        }
        auto& site = sites_[entry->second];
        if (!(site.categories & (1u << category))) {
            site.categories |= 1u << category;
            site.paths[category] = path;
        }
    }
    template <class Describe>
    void emit(Diagnostics& diagnostics, std::string_view code, std::span<const unsigned> priority,
              Describe describe) {
        const auto& functions = module_.functions;
        std::vector<size_t> order(sites_.size());
        for (size_t i = 0; i < order.size(); ++i) {
            order[i] = i;
        }
        std::stable_sort(order.begin(), order.end(), [&](size_t a, size_t b) {
            const auto& x = sites_[a];
            const auto& y = sites_[b];
            return std::tuple(x.value, x.span.file.value, x.span.begin) <
                   std::tuple(y.value, y.span.file.value, y.span.begin);
        });
        std::map<uint32_t, uint32_t> named;
        std::vector<std::pair<size_t, unsigned>> chosen;
        for (auto i : order) {
            const auto& site = sites_[i];
            auto& covered = named[site.function];
            for (auto category : priority) {
                auto bit = 1u << category;
                if ((site.categories & bit) && (every_site_ || !(covered & bit))) {
                    chosen.push_back({i, category});
                    covered |= site.categories;
                    break;
                }
            }
        }
        std::stable_sort(chosen.begin(), chosen.end(), [&](const auto& a, const auto& b) {
            const auto& x = sites_[a.first].span;
            const auto& y = sites_[b.first].span;
            return std::pair(x.file.value, x.begin) < std::pair(y.file.value, y.begin);
        });
        for (size_t n = 0; n < chosen.size() && n < 32; ++n) {
            const auto& site = sites_[chosen[n].first];
            auto category = chosen[n].second;
            std::vector<Label> labels;
            auto from = site.function;
            for (; reach_.parent[from] && labels.size() < 8; from = reach_.parent[from]) {
                auto through = from < reach_.through.size() ? reach_.through[from] : 0;
                const auto& caller = functions[reach_.parent[from]].name;
                labels.push_back({reach_.call[from],
                                  through == 3 ? "called implicitly from " + caller +
                                                     " (a copy, fill or comparison)"
                                               : "called from " + caller +
                                                     (through == 1   ? " through a function value"
                                                      : through == 2 ? " through an 'any' value"
                                                                     : "")});
            }
            FunctionId root{from};
            bool entry = root == module_.main ||
                         std::any_of(module_.tests.begin(), module_.tests.end(),
                                     [&](const TestCase& test) { return test.entry == root; });
            if (!reach_.parent[from] && !(entry && from == site.function &&
                                          site.span.begin == functions[from].span.begin)) {
                std::string how = root == module_.main ? "the program's entry point"
                                  : functions[from].exported
                                      ? root_word_ + "exported function " + functions[from].name
                                      : root_word_ + "function " + functions[from].name;
                for (const auto& test : module_.tests) {
                    if (test.entry == root) {
                        how = "test " + test.name;
                    }
                }
                labels.push_back({functions[from].span, "reached from " + how});
            }
            std::vector<unsigned> others;
            for (auto other : priority) {
                if (other != category && (site.categories & (1u << other))) {
                    others.push_back(other);
                }
            }
            auto [message, notes] = describe(site.subject, category, site.paths[category], others);
            diagnostics.emit({Severity::Error,
                              std::string(code),
                              std::move(message),
                              site.span,
                              std::move(labels),
                              std::move(notes),
                              {}});
        }
    }

  private:
    bool standard(uint32_t function) const {
        auto file = module_.functions[function].span.file.value;
        return file < standard_files_.size() && standard_files_[file];
    }
    const Module& module_;
    const EnvironmentReach& reach_;
    const std::vector<bool>& standard_files_;
    size_t categories_;
    std::string root_word_;
    bool every_site_ = false;
    std::vector<Site> sites_;
    std::map<std::tuple<uint32_t, uint32_t, uint32_t, bool, unsigned>, size_t> index_;
};
std::string joined_path(const std::vector<std::string>& path) {
    std::string through;
    for (size_t i = 0; i < path.size() && i < 6; ++i) {
        through += (through.empty() ? "" : " -> ") + path[i];
    }
    return through;
}
}

bool RuntimeFeatures::fp_simd(TypeId type) {
    return fp_simd_type(type, 0);
}

bool RuntimeFeatures::fp_simd_type(TypeId type, unsigned depth) {
    const auto& types = module_.types;
    if (!types.valid(type) || type.value >= fp_simd_.size() || depth > 64) {
        return false;
    }
    if (fp_simd_[type.value]) {
        return fp_simd_[type.value] == 2;
    }
    fp_simd_[type.value] = 1; // Recursive types through pointers end here.
    bool found = false;
    auto within = [&](TypeId element) { found = found || fp_simd_type(element, depth + 1); };
    switch (types[type].kind) {
    case TypeKind::Float:
        // Scalar f32 and f64 are baseline Wasm values even with SIMD disabled.
        found = !module_.target.is_wasm() || types.numeric(type).bits < 32;
        break;
    case TypeKind::Record:
    case TypeKind::Tuple:
        found = types.record(type).simd;
        for (const auto& field : types.record(type).fields) {
            within(field.type);
        }
        break;
    case TypeKind::Enum:
        for (const auto& variant : types.enumeration(type).variants) {
            within(variant.payload);
        }
        break;
    case TypeKind::Array:
        within(types.array(type).element);
        break;
    case TypeKind::ManualStorage:
        within(types.manual_storage(type).element);
        break;
    case TypeKind::Cell:
        within(types.cell(type).element);
        break;
    default:
        break;
    }
    fp_simd_[type.value] = found ? 2 : 1;
    return found;
}

bool RuntimeFeatures::fp_simd(const Function& function, const Instruction& in) {
    if (in.op != Op::Asm) {
        return false;
    }
    auto id = cfg::asm_id(function, in);
    if (id.value >= function.asm_blocks.size()) {
        return false;
    }
    const auto& block = function.asm_blocks[id.value];
    return block.vector_clobbers != 0 ||
           std::any_of(block.operands.begin(), block.operands.end(), [](const auto& operand) {
               return operand.reg.kind == AsmRegisterClass::Vector ||
                      operand.scratch == AsmRegisterClass::Vector;
           });
}

namespace {
bool wasm_scalar(const Types& types, TypeId type) {
    auto kind = types[type].kind;
    return kind == TypeKind::Pointer || kind == TypeKind::Integer || kind == TypeKind::Bool ||
           (kind == TypeKind::Float && types.numeric(type).bits >= 32);
}

bool reserved_wasm_symbol(std::string_view name) {
    return name.empty() || name.find('\0') != std::string_view::npos || name == "memory" ||
           name.starts_with("__") || name.starts_with("llvm.") || runtime_symbol(name) ||
           name == "yugo_env_trap" || name == "memcpy" || name == "memmove" || name == "memset" ||
           name == "memcmp" || name == "bcmp";
}
} // namespace

std::optional<WasmProblem> wasm_problem(const Module& module, const EnvironmentReach& reach,
                                        RuntimeFeatures& features) {
    const auto& types = module.types;
    for (const auto& global : module.globals) {
        if (global.external || global.exported) {
            return WasmProblem{global.span,
                               "wasm32 does not import or export globals; expose "
                               "a buffer through an exported pointer function",
                               true};
        }
        if (global.type && features.fp_simd(global.type)) {
            return WasmProblem{global.span,
                               "wasm32 storage does not support SIMD or 16-bit floats"};
        }
    }
    for (size_t i = 1; i < module.functions.size(); ++i) {
        const auto& fn = module.functions[i];
        if (!reach.reached[i]) {
            continue;
        }
        if (fn.exported || (fn.external && !fn.dynamic_interface)) {
            if (reserved_wasm_symbol(fn.symbol)) {
                return WasmProblem{fn.span,
                                   "invalid or reserved wasm32 symbol '" + fn.symbol +
                                       "'; choose another linkage name",
                                   true};
            }
            if (fn.variadic || fn.stdcall ||
                (types[fn.result].kind != TypeKind::Void && !wasm_scalar(types, fn.result)) ||
                std::any_of(fn.parameters.begin(), fn.parameters.end(), [&](const auto& param) {
                    return param.convention != Convention::Owned || !wasm_scalar(types, param.type);
                })) {
                return WasmProblem{fn.span,
                                   "wasm32 imports and exports require a fixed signature "
                                   "of integers, Bool, f32, f64 or data pointers; pass "
                                   "buffers by pointer and length",
                                   true};
            }
        }
        if (fn.naked || !fn.asm_blocks.empty()) {
            return WasmProblem{fn.span, "wasm32 does not support inline assembly"};
        }
        if (features.fp_simd(fn.result)) {
            return WasmProblem{fn.span, "wasm32 does not support SIMD or 16-bit floating results"};
        }
        for (const auto& block : fn.blocks) {
            for (const auto& in : block.instructions) {
                if (in.op != Op::Raw) {
                    continue;
                }
                if ((in.raw >= RawOp::AtomicNew && in.raw <= RawOp::SpinHint) ||
                    in.raw == RawOp::AtomicLoadAt || in.raw == RawOp::AtomicStoreAt ||
                    cfg::raw_device_only(in.raw) || cfg::raw_arm64(in.raw) ||
                    cfg::raw_x86(in.raw)) {
                    return WasmProblem{in.span,
                                       "wasm32 does not support '" +
                                           std::string(cfg::raw_contract(in.raw).name) +
                                           "'; select a scalar implementation with "
                                           "const if target.is_wasm32",
                                       false, static_cast<uint32_t>(i)};
                }
            }
        }
    }
    return std::nullopt;
}

void check_environment(const Module& module, Diagnostics& diagnostics,
                       const std::vector<bool>& standard_files) {
    if (module.target.has_runtime()) {
        return;
    }
    const auto& functions = module.functions;
    auto reach = environment_reach(module);
    RuntimeFeatures features(module);
    if (module.target.is_wasm()) {
        if (auto problem = wasm_problem(module, reach, features)) {
            Diagnostic error{Severity::Error,
                             problem->linkage ? "E0853" : "E0854",
                             problem->message,
                             problem->span,
                             {},
                             {},
                             {}};
            auto at = problem->function;
            for (unsigned n = 0; at && reach.parent[at] && n < 64; ++n) {
                auto file = functions[at].span.file.value;
                if (file >= standard_files.size() || !standard_files[file]) {
                    break;
                }
                error.span = reach.call[at];
                at = reach.parent[at];
            }
            if (at != problem->function) {
                error.labels.push_back({problem->span, "unsupported operation here"});
            }
            diagnostics.emit(std::move(error));
        }
    }
    auto environment = std::string(environment_name(module.target.environment));
    Reporter runtime(module, reach, standard_files, std::size(feature_table));
    Reporter registers(module, reach, standard_files, 1);
    for (uint32_t f = 1; f < functions.size(); ++f) {
        if (!reach.reached[f]) {
            continue;
        }
        const auto& function = functions[f];
        FunctionId id{f};
        auto bit = [](RuntimeFeature feature) { return static_cast<unsigned>(feature); };
        if (id == module.main || std::any_of(module.tests.begin(), module.tests.end(),
                                             [&](const TestCase& t) { return t.entry == id; })) {
            runtime.found(f, function.span, bit(RuntimeFeature::ProgramEntry),
                          id == module.main ? "'main'" : "a test", false);
        }
        if (function.traced) {
            runtime.found(f, function.span, bit(RuntimeFeature::Tracing),
                          "'" + plain_name(function.name) + "'", false);
        }
        for (size_t l = 1; l < function.locals.size(); ++l) {
            auto type = function.locals[l].type;
            auto missing = features.required(type).bits & ~module.target.runtime_profile.enabled();
            bool registers_required = !module.target.simd && features.fp_simd(type);
            if (missing || registers_required) {
                auto subject = "a value of type '" + module.types[type].name + "'";
                while (missing) {
                    runtime.found(f, function.locals[l].span, std::countr_zero(missing), subject,
                                  true);
                    missing &= missing - 1;
                }
                if (registers_required) {
                    registers.found(f, function.locals[l].span, 0, subject, true);
                }
            }
        }
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                if (auto feature = features.of(function, in);
                    feature && !module.target.allows(*feature)) {
                    runtime.found(f, in.span, bit(*feature),
                                  in.op == Op::Print ? "print" : "this operation", false);
                }
                if (!module.target.simd && features.fp_simd(function, in)) {
                    registers.found(f, in.span, 0, "this assembly", false);
                }
            }
        }
    }
    std::vector<unsigned> priority;
    for (auto feature : report_priority) {
        priority.push_back(static_cast<unsigned>(feature));
    }
    runtime.emit(
        diagnostics, "E0840", priority,
        [&](const std::string& subject, unsigned category, const std::vector<std::string>& path,
            const std::vector<unsigned>& others) {
            auto feature = static_cast<RuntimeFeature>(category);
            auto explanation = std::string(runtime_feature_explanation(feature));
            std::vector<std::string> notes;
            if (path.size() > 1) {
                notes.push_back("it needs " + explanation + " through " + joined_path(path));
            }
            std::string also;
            for (auto other : others) {
                also +=
                    (also.empty() ? "" : "; ") +
                    std::string(runtime_feature_explanation(static_cast<RuntimeFeature>(other)));
            }
            if (!also.empty()) {
                notes.push_back("it also needs " + also);
            }
            if (module.target.runtime_profile.external()) {
                auto name = std::string(runtime_feature_name(feature));
                notes.push_back("the selected external runtime does not provide " + explanation);
                notes.emplace_back(runtime_feature_help(feature));
                return std::pair{subject + " requires the '" + name + "' runtime capability",
                                 std::move(notes)};
            }
            if (module.target.is_wasm() && feature == RuntimeFeature::Threads) {
                notes.emplace_back("run single-threaded or coordinate through the host");
            } else if (module.target.is_wasm() && feature == RuntimeFeature::Owners) {
                notes.emplace_back(
                    "keep values inline or use bare.Box with a caller-supplied bare.Heap");
            } else {
                notes.push_back(std::string(runtime_feature_help(feature)));
            }
            return std::pair{subject + " needs the Yugo runtime (" + explanation + "), which a " +
                                 environment + " build does not have",
                             std::move(notes)};
        });
    std::vector<unsigned> only{0};
    registers.emit(
        diagnostics, "E0841", only,
        [&](const std::string& subject, unsigned, const std::vector<std::string>& path,
            const std::vector<unsigned>&) {
            std::vector<std::string> notes;
            if (path.size() > 1) {
                notes.push_back("it uses them through " + joined_path(path));
            }
            if (module.target.is_wasm()) {
                notes.emplace_back("use scalar integers, f32 or f64");
                return std::pair{subject + " uses SIMD or 16-bit floats unsupported on wasm32",
                                 std::move(notes)};
            }
            notes.push_back(std::string(environment_info(module.target.environment).fp_note));
            return std::pair{subject + " uses floating-point or SIMD registers, which this " +
                                 environment + " build does not use",
                             std::move(notes)};
        });
}

namespace {
template <class Root, class Opaque, class Sites, class Describe>
void check_transitive(const Module& module, Diagnostics& diagnostics,
                      const std::vector<bool>& standard_files, const CallTargets& targets,
                      std::string_view code, std::string root_word, size_t kinds,
                      std::span<const unsigned> priority, Root root, Opaque opaque, Sites sites,
                      Describe describe) {
    const auto& functions = module.functions;
    if (std::none_of(functions.begin(), functions.end(), root)) {
        return;
    }
    EnvironmentReach reach;
    reach.reached.assign(functions.size(), 0);
    reach.destructor.assign(functions.size(), 0);
    reach.parent.assign(functions.size(), 0);
    reach.call.assign(functions.size(), SourceSpan{});
    reach.through.assign(functions.size(), 0);
    std::vector<uint32_t> work;
    auto enter = [&](FunctionId function, uint32_t parent, SourceSpan call, bool destructor,
                     uint8_t through) {
        if (!function || function.value >= functions.size() || reach.reached[function.value]) {
            return;
        }
        const auto& callee = functions[function.value];
        if (callee.external || callee.gpu_entry || (parent && opaque(callee))) {
            return;
        }
        reach.reached[function.value] = 1;
        reach.destructor[function.value] = destructor;
        reach.through[function.value] = through;
        reach.parent[function.value] = parent;
        reach.call[function.value] = call;
        work.push_back(function.value);
    };
    auto standard = [&](uint32_t function) {
        auto file = functions[function].span.file.value;
        return file < standard_files.size() && standard_files[file];
    };
    // User roots first, then the library's promises: a function both reach is chained to
    // the user's code.
    std::vector<std::vector<Callee>> edges(functions.size());
    for (bool library_roots : {false, true}) {
        for (uint32_t f = 1; f < functions.size(); ++f) {
            if (root(functions[f]) && standard(f) == library_roots) {
                enter(FunctionId{f}, 0, {}, false, 0);
            }
        }
        while (!work.empty()) {
            auto function = work.back();
            work.pop_back();
            edges[function] = callees(module, functions[function], &targets);
            for (const auto& callee : edges[function]) {
                enter(callee.function, function, callee.span, callee.destructor, callee.through);
            }
        }
    }
    auto library = [&](FunctionId function) {
        return function && function.value < functions.size() && reach.reached[function.value] &&
               standard(function.value);
    };
    struct Own {
        SourceSpan span;
        unsigned kind;
        std::string subject;
    };
    std::vector<std::vector<Own>> own(functions.size());
    std::vector<std::vector<std::vector<std::string>>> reasons(functions.size());
    std::vector<uint32_t> reached_library;
    for (uint32_t f = 1; f < functions.size(); ++f) {
        if (!reach.reached[f]) {
            continue;
        }
        sites(f, [&](SourceSpan span, unsigned kind, std::string subject) {
            own[f].push_back({span, kind, std::move(subject)});
        });
        if (standard(f)) {
            reached_library.push_back(f);
            reasons[f].resize(kinds);
            for (const auto& site : own[f]) {
                if (reasons[f][site.kind].empty()) {
                    reasons[f][site.kind] = {plain_name(functions[f].name)};
                }
            }
        }
    }
    for (bool changed = true; changed;) {
        changed = false;
        for (auto f : reached_library) {
            for (const auto& edge : edges[f]) {
                if (!library(edge.function)) {
                    continue;
                }
                const auto& inner = reasons[edge.function.value];
                for (unsigned kind = 0; kind < kinds; ++kind) {
                    if (reasons[f][kind].empty() && !inner[kind].empty() &&
                        inner[kind].size() < 64) {
                        reasons[f][kind] = {plain_name(functions[f].name)};
                        reasons[f][kind].insert(reasons[f][kind].end(), inner[kind].begin(),
                                                inner[kind].end());
                        changed = true;
                    }
                }
            }
        }
    }
    auto promised = [&](uint32_t function) {
        auto at = function;
        while (standard(at) && reach.parent[at]) {
            at = reach.parent[at];
        }
        return standard(at);
    };
    Reporter reporter(module, reach, standard_files, kinds, std::move(root_word), true);
    for (uint32_t f = 1; f < functions.size(); ++f) {
        if (!reach.reached[f]) {
            continue;
        }
        if (!standard(f) || promised(f)) {
            for (auto& site : own[f]) {
                reporter.found(f, site.span, site.kind, std::move(site.subject), false);
            }
        }
        if (standard(f)) {
            continue;
        }
        for (const auto& edge : edges[f]) {
            if (!library(edge.function)) {
                continue;
            }
            const auto& inner = reasons[edge.function.value];
            for (unsigned kind = 0; kind < kinds; ++kind) {
                if (!inner[kind].empty()) {
                    reporter.found_call(f, edge.span, kind,
                                        "'" + plain_name(functions[edge.function.value].name) + "'",
                                        edge.destructor, inner[kind]);
                }
            }
        }
    }
    reporter.emit(diagnostics, code, priority, describe);
}
constexpr std::string_view indirect_note =
    "a value of this type can come from foreign code or raw memory, so its target is unknown: "
    "call the function directly, or keep values of the type out of raw pointers and C "
    "signatures";
std::vector<std::string> path_notes(const std::vector<std::string>& path,
                                    const std::vector<unsigned>& others, std::string_view verb,
                                    std::string_view (*kind_name)(unsigned)) {
    std::vector<std::string> notes;
    if (path.size() > 1) {
        notes.push_back("it may " + std::string(verb) + " through " + joined_path(path));
    }
    std::string also;
    for (auto other : others) {
        also += (also.empty() ? "" : "; ") + std::string(kind_name(other));
    }
    if (!also.empty()) {
        notes.push_back("it may also " + std::string(verb) + " on " + also);
    }
    return notes;
}
}

void check_no_trap(const Module& module, Diagnostics& diagnostics,
                   const std::vector<bool>& standard_files) {
    if (std::none_of(module.functions.begin(), module.functions.end(),
                     [](const Function& function) { return function.no_trap; })) {
        return;
    }
    CallTargets targets(module);
    TrapPredicate predicate(module, standard_files, targets);
    std::vector<unsigned> priority;
    for (auto kind : {TrapKind::Runtime, TrapKind::Foreign, TrapKind::Indirect, TrapKind::State,
                      TrapKind::Explicit, TrapKind::Bounds, TrapKind::Overflow, TrapKind::Division,
                      TrapKind::Shift, TrapKind::Conversion, TrapKind::Argument, TrapKind::Null}) {
        priority.push_back(static_cast<unsigned>(kind));
    }
    check_transitive(
        module, diagnostics, standard_files, targets, "E0852", "@no_trap ", trap_kind_count,
        priority, [](const Function& function) { return function.no_trap; },
        [](const Function&) { return false; },
        [&](uint32_t function, auto found) {
            for (const auto& site : predicate.sites(function)) {
                found(site.span, static_cast<unsigned>(site.kind), site.subject);
            }
        },
        [&](const std::string& subject, unsigned category, const std::vector<std::string>& path,
            const std::vector<unsigned>& others) {
            auto kind = static_cast<TrapKind>(category);
            auto notes = path_notes(path, others, "trap", [](unsigned other) {
                return trap_kind_name(static_cast<TrapKind>(other));
            });
            switch (kind) {
            case TrapKind::Overflow:
                notes.push_back("write '&+', '&-' or '&*' to wrap, or use core.checked_add and "
                                "its relatives to handle overflow");
                break;
            case TrapKind::Division:
                notes.push_back("divide by a constant other than 0, or test the divisor and "
                                "use core.checked_divide");
                break;
            case TrapKind::Shift:
                notes.push_back("shift by a constant below the width, or mask the count");
                break;
            case TrapKind::Conversion:
                notes.push_back("convert with 'truncating:', or test the value first");
                break;
            case TrapKind::Bounds:
                notes.push_back("index with a constant in range, iterate, or use an accessor "
                                "that returns an Optional");
                break;
            case TrapKind::Explicit:
                notes.push_back("a @no_trap function never reaches a check that stops the "
                                "program");
                break;
            case TrapKind::Argument:
                notes.push_back("pass a constant the operation accepts");
                break;
            case TrapKind::Runtime:
                notes.push_back("the Yugo runtime's services may stop the program: use the "
                                "bare library's fallible equivalents");
                break;
            case TrapKind::Indirect:
                notes.push_back(std::string(indirect_note));
                break;
            case TrapKind::Foreign:
                notes.push_back("assert that the foreign function never traps with @no_trap "
                                "on its @extern declaration");
                break;
            case TrapKind::State:
                notes.push_back("async functions and generators cannot be @no_trap");
                break;
            case TrapKind::Null:
                notes.push_back("the program gives a value of this function type nil, so a "
                                "call through one checks for it: keep such values functions");
                break;
            }
            return std::pair{subject + " may trap (" + std::string(trap_kind_name(kind)) +
                                 ") in code reached from a @no_trap function",
                             std::move(notes)};
        });
}
void check_no_alloc(const Module& module, Diagnostics& diagnostics,
                    const std::vector<bool>& standard_files) {
    if (std::none_of(module.functions.begin(), module.functions.end(),
                     [](const Function& function) { return function.no_alloc; })) {
        return;
    }
    CallTargets targets(module);
    std::vector<unsigned> priority;
    for (auto kind : {AllocationKind::Heap, AllocationKind::Runtime, AllocationKind::Foreign,
                      AllocationKind::Indirect}) {
        priority.push_back(static_cast<unsigned>(kind));
    }
    check_transitive(
        module, diagnostics, standard_files, targets, "E0851", "@no_alloc ", allocation_kind_count,
        priority, [](const Function& function) { return function.no_alloc; },
        // A heap's allocate is the allocation: its body is never a reason of its own.
        [](const Function& function) { return function.allocates; },
        [&](uint32_t function, auto found) {
            for (const auto& site : allocation_sites(module, module.functions[function], targets)) {
                found(site.span, static_cast<unsigned>(site.kind), site.subject);
            }
        },
        [&](const std::string& subject, unsigned category, const std::vector<std::string>& path,
            const std::vector<unsigned>& others) {
            auto kind = static_cast<AllocationKind>(category);
            auto notes = path_notes(path, others, "allocate", [](unsigned other) {
                return allocation_kind_name(static_cast<AllocationKind>(other));
            });
            switch (kind) {
            case AllocationKind::Heap:
                notes.push_back("allocate before entering, or keep a fixed capacity: "
                                "bare.FixedVector, bare.RingBuffer, bare.FixedString, or "
                                "Vector.push_within_capacity");
                break;
            case AllocationKind::Runtime:
                notes.push_back("the runtime allocates for owners, collections, threads and "
                                "allocators: keep values inline or in bare's fixed-capacity "
                                "containers");
                break;
            case AllocationKind::Foreign:
                notes.push_back("assert that the foreign function never allocates with "
                                "@no_alloc on its @extern declaration");
                break;
            case AllocationKind::Indirect:
                notes.push_back(std::string(indirect_note));
                break;
            }
            return std::pair{subject + " may allocate (" + std::string(allocation_kind_name(kind)) +
                                 ") in code reached from a @no_alloc function",
                             std::move(notes)};
        });
}
}
