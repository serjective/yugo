#include "collect.h"

namespace yugo::detail {
namespace {
bool kernel_attribute(const Compilation& c, NodeId attribute) {
    return c.atoms.get(c.ast[attribute].name) == "kernel";
}
bool graphics_attribute(const Compilation& c, NodeId attribute) {
    auto spelling = c.atoms.get(c.ast[attribute].name);
    return spelling == "vertex" || spelling == "fragment";
}
}
void Collector::collect_kernels() {
    for (auto id : declarations_) {
        const auto syntax = node(id);
        if (syntax.kind == NodeKind::Function) {
            if (syntax.attributes.count) {
                auto attributes = c_.ast.children(syntax.attributes);
                if (std::any_of(attributes.begin(), attributes.end(),
                                [&](NodeId a) { return graphics_attribute(c_, a); })) {
                    shader_declaration(id);
                } else {
                    kernel_declaration(id);
                }
            }
            continue;
        }
        if (!nested_kind(syntax.kind)) {
            continue;
        }
        const auto members_span = c_.ast.children(id);
        const std::vector<NodeId> members(members_span.begin(), members_span.end());
        for (auto member : members) {
            if (node(member).kind != NodeKind::Function || !node(member).attributes.count) {
                continue;
            }
            for (auto attribute : c_.ast.children(node(member).attributes)) {
                if (kernel_attribute(c_, attribute)) {
                    c_.diagnostics.emit(
                        {Severity::Error,
                         "E0600",
                         "a kernel is a free function, not a member of '" + name(syntax.name) + "'",
                         node(attribute).span,
                         {},
                         {"move it out of '" + name(syntax.name) + "'"},
                         {}});
                    break;
                }
            }
        }
    }
}
bool Collector::gpu_handle(sem::TypeId type) const {
    const auto& t = sem_.types[type];
    auto definition = t.definition ? t.definition : type;
    for (auto spelling :
         {"gpu.ThreadInfo", "gpu.ThreadIndex", "gpu.LocalIndex", "gpu.GridWrite", "gpu.AtomicSpan",
          "gpu.UnsafeGridWrite", "gpu.GridChunks", "gpu.GroupWrite", "gpu.GroupRead",
          "gpu.GroupAtomics", "gpu.UnsafeGroupMemory", "gpu.Kernel", "gpu.GroupInfo",
          "gpu.GroupKernel", "gpu.DeviceBuffer", "gpu.Device", "gpu.TextureRead"}) {
        if (definition == sem_.types.named(spelling)) {
            return true;
        }
    }
    return false;
}
// Position-owned values must be supplied by the group expansion, never by its callers.
bool Collector::group_parameter(sem::EntryParameter::Kind kind) {
    using Kind = sem::EntryParameter::Kind;
    return kind == Kind::Value || kind == Kind::ReadSpan || kind == Kind::Matrix ||
           kind == Kind::UnsafeGridWrite;
}
bool Collector::device_plain(sem::TypeId type, unsigned depth) {
    if (!sem_.types.valid(type) || depth > 64) {
        return false;
    }
    using K = sem::TypeKind;
    switch (sem_.types[type].kind) {
    case K::Bool:
    case K::Integer:
    case K::Float:
    case K::Char:
        return true;
    case K::Record:
    case K::Tuple: {
        if (gpu_handle(type)) {
            return false;
        }
        const auto& record = sem_.types.record(type);
        // Matrix fragments are distributed across subgroup lanes.
        if (record.noncopyable || record.destructor || record.scoped || record.closure ||
            record.callable || record.coroutine || record.union_layout || record.matrix) {
            return false;
        }
        auto fields = record.fields;
        for (const auto& field : fields) {
            if (!device_plain(field.type, depth + 1)) {
                return false;
            }
        }
        return true;
    }
    case K::Enum: {
        const auto& enumeration = sem_.types.enumeration(type);
        if (enumeration.noncopyable || enumeration.variants.empty()) {
            return false;
        }
        auto variants = enumeration.variants;
        for (const auto& variant : variants) {
            if (variant.payload && !device_plain(variant.payload, depth + 1)) {
                return false;
            }
        }
        return true;
    }
    case K::Array: {
        auto array = sem_.types.array(type);
        return !array.count.parameter && device_plain(array.element, depth + 1);
    }
    default:
        return false;
    }
}
void Collector::kernel_declaration(NodeId id) {
    const auto syntax = node(id);
    const auto attributes_span = c_.ast.children(syntax.attributes);
    const std::vector<NodeId> attributes(attributes_span.begin(), attributes_span.end());
    NodeId attribute;
    for (auto candidate : attributes) {
        if (!kernel_attribute(c_, candidate)) {
            continue;
        }
        if (!attribute) {
            attribute = candidate;
            continue;
        }
        c_.diagnostics.emit({Severity::Error,
                             "E0600",
                             "a function is marked as a kernel once",
                             node(candidate).span,
                             {{node(attribute).span, "first marked here"}},
                             {},
                             {}});
    }
    if (!attribute) {
        return;
    }
    const auto marked = Label{node(attribute).span, "marked as a kernel here"};
    bool valid = true;
    auto invalid = [&](SourceSpan span, std::string code, std::string message,
                       std::vector<std::string> notes = {}) {
        c_.diagnostics.emit({Severity::Error,
                             std::move(code),
                             std::move(message),
                             span,
                             {marked},
                             std::move(notes),
                             {}});
        valid = false;
    };
    const auto& named = node(id);
    const SourceSpan declared{named.span.file, named.name_offset,
                              named.name_offset + static_cast<uint32_t>(name(named.name).size())};
    uint32_t subgroups = 0;
    if (auto arguments = c_.ast.children(attribute); arguments.size()) {
        subgroups = group_subgroups(arguments, marked);
        valid &= subgroups != 0;
    }
    bool generic = syntax.generics.count;
    if (subgroups && generic) {
        invalid(declared, "E0600", "a group program cannot be generic",
                {"group programs name concrete types; write one per instance"});
    }
    if (syntax.modifiers & Async) {
        invalid(declared, "E0600", "a kernel cannot be async");
    } else if (syntax.marks & Generator) {
        invalid(declared, "E0600", "a generator cannot be a kernel");
    } else if (syntax.modifiers & CompileTime) {
        invalid(declared, "E0600", "a const function cannot be a kernel");
    }
    if (!valid) {
        return;
    }
    if (name(syntax.name) == "main") {
        invalid(declared, "E0600", "'main' cannot be a kernel");
    }
    auto found = sem_.names.find(qualified_name(id));
    if (found == sem_.names.end() || sem_.functions[found->second.value].syntax != id) {
        return;
    }
    const auto& function = sem_.functions[found->second.value];
    if (function.external || function.exported) {
        invalid(declared, "E0600",
                std::string("a kernel cannot have C linkage (@") +
                    (function.external ? "extern" : "export") + ")",
                {"export host code that dispatches the kernel instead"});
    }
    if (function.poisoned) {
        return;
    }
    const auto void_type = sem::builtin(mir::Builtin::Void);
    if (function.result != void_type) {
        invalid(syntax.return_type() ? node(syntax.return_type()).span : declared, "E0600",
                "a kernel returns nothing", {"write results through a gpu.GridWrite<T> parameter"});
    }
    const auto parameters_span = c_.ast.children(id);
    const std::vector<NodeId> parameters(parameters_span.begin(), parameters_span.end());
    auto whole = [&](NodeId parameter) {
        auto annotation = node(parameter).annotation();
        return annotation ? joined(node(parameter).span, node(annotation).span)
                          : node(parameter).span;
    };
    auto thread = sem_.types.named("gpu.ThreadInfo");
    auto grid_write = sem_.types.named("gpu.GridWrite");
    auto atomic_span = sem_.types.named("gpu.AtomicSpan");
    auto unsafe_grid_write = sem_.types.named("gpu.UnsafeGridWrite");
    auto kernel_type = sem_.types.named("gpu.Kernel");
    auto group_write = sem_.types.named("gpu.GroupWrite");
    auto group_read = sem_.types.named("gpu.GroupRead");
    auto group_atomics = sem_.types.named("gpu.GroupAtomics");
    auto unsafe_group = sem_.types.named("gpu.UnsafeGroupMemory");
    if (!thread || !grid_write || !atomic_span || !unsafe_grid_write || !kernel_type ||
        !group_write || !group_read || !group_atomics || !unsafe_group) {
        invalid(declared, "E0600", "kernels require the gpu module",
                {"import gpu, which declares ThreadInfo, GridWrite and Kernel"});
        return;
    }
    if (!kernel_thread_contract(thread, declared)) {
        return;
    }
    sem_.kernel_thread = thread;
    uint32_t group_threads = 0;
    sem::TypeId group_kernel;
    if (subgroups) {
        auto group_info = sem_.types.named("gpu.GroupInfo");
        group_kernel = sem_.types.named("gpu.GroupKernel");
        if (!group_info || !group_kernel) {
            invalid(declared, "E0600", "group programs require the gpu module's GroupInfo");
            return;
        }
        if (!kernel_thread_contract(group_info, declared, true)) {
            return;
        }
        thread = group_info;
        const auto& caps = c_.module.device_capabilities();
        uint64_t threads = uint64_t(subgroups) * caps.simd_width;
        if (!caps.simd_width) {
            invalid(declared, "E0604",
                    "group programs need a GPU target with a fixed subgroup width",
                    {"this target's subgroup width varies; write a @kernel with gpu.ThreadInfo"});
            return;
        }
        if (threads > caps.max_group_threads) {
            invalid(declared, "E0604",
                    std::to_string(subgroups) + " subgroups of " + std::to_string(caps.simd_width) +
                        " threads exceed the GPU target's " +
                        std::to_string(caps.max_group_threads) + " threads per group");
            return;
        }
        group_threads = static_cast<uint32_t>(threads);
    }
    if (parameters.empty() || function.parameters.front().type != thread ||
        function.parameters.front().convention != mir::Convention::Owned) {
        invalid(parameters.empty() ? declared : whole(parameters.front()), "E0600",
                subgroups ? "a group program's first parameter is gpu.GroupInfo"
                          : "a kernel's first parameter is gpu.ThreadInfo",
                {subgroups ? "the compiler passes the program its group: `_ g: gpu.GroupInfo`"
                           : "the compiler passes each GPU thread its position: `_ t: gpu.ThreadInfo`"});
        return;
    }
    sem::Entry kernel;
    kernel.info = thread;
    kernel.group_threads = group_threads;
    if (group_threads) {
        group_programs_.insert(found->second.value);
    }
    kernel.function = found->second;
    kernel.span = declared;
    kernel.generic = generic;
    std::vector<sem::TypeId> hosts;
    for (size_t i = 1; i < function.parameters.size() && i < parameters.size(); ++i) {
        const auto& parameter = function.parameters[i];
        auto annotation = node(parameters[i]).annotation();
        auto where = annotation ? node(annotation).span : node(parameters[i]).span;
        auto type = parameter.type;
        if (parameter.convention != mir::Convention::Owned) {
            invalid(whole(parameters[i]), "E0600", "kernel parameters are passed by value",
                    {"every GPU thread receives its own copy of each argument"});
            continue;
        }
        if (!type) {
            valid = false;
            continue;
        }
        sem::EntryParameter mapped;
        auto matrix_write = sem_.types.named("tile.MatrixWrite");
        if (subgroups && matrix_write && sem_.types[type].definition == matrix_write) {
            mapped.kind = sem::EntryParameter::Kind::BlockWrite;
            mapped.host = type;
            mapped.device = type;
        } else if (!kernel_parameter(type, where, marked, generic, mapped)) {
            valid = false;
            continue;
        }
        if (subgroups && !group_parameter(mapped.kind) &&
            !(matrix_write && sem_.types[type].definition == matrix_write)) {
            bool memory = sem::EntryParameter::group(mapped.kind);
            invalid(whole(parameters[i]), "E0614",
                    memory ? "a group program gets its group memory from the compiler"
                           : "a group program cannot take per-thread views",
                    {memory ? "remove the parameter; blocks staged through group memory are "
                              "planned by the compiler"
                            : "take values, ReadSpan<T>, tile.Matrix<T> or tile.MatrixWrite<T>; "
                              "unsafe code may write a gpu.UnsafeGridWrite<T>"});
            continue;
        }
        if (sem::EntryParameter::group(mapped.kind)) {
            kernel.parameters.push_back(mapped);
            continue;
        }
        mapped.argument = static_cast<uint32_t>(hosts.size());
        hosts.push_back(mapped.host);
        kernel.parameters.push_back(mapped);
    }
    if (!valid) {
        return;
    }
    kernel.arguments = hosts.size() == 1 ? hosts.front() : sem_.types.tuple(hosts);
    kernel.reference =
        subgroups ? sem_.types.apply(group_kernel, {{kernel.arguments, {}}, {{}, {group_threads, {}}}})
                  : sem_.types.apply(kernel_type, {{kernel.arguments, {}}});
    if (sem_.entries.size() >= 65536) {
        error(id, "E0900", "kernel count exceeds the limit of 65536");
        return;
    }
    sem_.entries.push_back(std::move(kernel));
}
std::string group_tile_problem(uint64_t rows, uint64_t columns, uint64_t stride) {
    if (rows < 1 || columns < 1) {
        return "a group tile has at least one row and one column";
    }
    if (stride < columns) {
        return "a group tile's stride (" + std::to_string(stride) + ") is below its columns (" +
               std::to_string(columns) + ")";
    }
    if (rows > UINT32_MAX || stride > UINT32_MAX) {
        return "a group tile holds at most 2^32 rows of 2^32 elements";
    }
    return {};
}
bool Collector::kernel_parameter(sem::TypeId type, SourceSpan where, const Label& marked,
                                 bool deferred, sem::EntryParameter& mapped) {
    auto invalid = [&](std::string code, std::string message,
                       std::vector<std::string> notes = {}) {
        c_.diagnostics.emit({Severity::Error,
                             std::move(code),
                             std::move(message),
                             where,
                             {marked},
                             std::move(notes),
                             {}});
        return false;
    };
    auto later = [&](sem::TypeId t) { return deferred && t && sem_.types.symbolic(t); };
    auto plain = [&](sem::TypeId t) { return later(t) || device_plain(t); };
    auto target = c_.module.device_target();
    bool wide = target && target->api == DeviceApi::Cuda && target->capabilities.int64_atomics;
    std::string_view atomic_types = wide ? "i32, u32, i64, u64 or f32" : "i32, u32 or f32";
    auto atomic = [&](sem::TypeId t) {
        return later(t) || t == sem::builtin(mir::Builtin::I32) ||
               t == sem::builtin(mir::Builtin::U32) || t == sem::builtin(mir::Builtin::F32) ||
               (wide &&
                (t == sem::builtin(mir::Builtin::I64) || t == sem::builtin(mir::Builtin::U64)));
    };
    const auto& t = sem_.types[type];
    auto spelled = "'" + t.name + "'";
    auto named = [&](const char* spelling) {
        auto definition = sem_.types.named(spelling);
        return definition && t.definition == definition;
    };
    mapped.device = type;
    if (t.kind == sem::TypeKind::Span) {
        auto span = sem_.types.span(type);
        if (span.writable) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0601",
                 "a kernel cannot take an exclusive view " + spelled,
                 where,
                 {marked},
                 {"every GPU thread would hold the same WriteSpan, so writes could race",
                  "take gpu.GridWrite<" + sem_.types[span.element].name +
                      "> to write at each thread's own index; the host still passes the "
                      "WriteSpan"},
                 {}});
            return false;
        }
        if (!plain(span.element)) {
            return invalid("E0600",
                           "a kernel view's elements must be plain data, not '" +
                               sem_.types[span.element].name + "'",
                           {"GPU buffers hold scalars and structs, tuples, enums and fixed "
                            "arrays of them"});
        }
        mapped.kind = sem::EntryParameter::Kind::ReadSpan;
        mapped.host = type;
        return true;
    }
    if (t.kind == sem::TypeKind::Record &&
        (named("gpu.GridWrite") || named("gpu.AtomicSpan") || named("gpu.UnsafeGridWrite"))) {
        auto element = t.arguments.empty() ? sem::TypeId{} : t.arguments.front().type;
        auto element_name = element ? sem_.types[element].name : std::string("?");
        const char* kind_name = named("gpu.GridWrite")    ? "gpu.GridWrite"
                                : named("gpu.AtomicSpan") ? "gpu.AtomicSpan"
                                                          : "gpu.UnsafeGridWrite";
        if (!plain(element)) {
            return invalid("E0600", std::string(kind_name) +
                                        " elements must be plain data, not '" + element_name +
                                        "'");
        }
        if (named("gpu.AtomicSpan") && !atomic(element)) {
            return invalid("E0600",
                           "gpu.AtomicSpan elements are " + std::string(atomic_types) + ", not '" +
                               element_name + "'",
                           {"use an atomic element type supported by the selected GPU target"});
        }
        mapped.kind = named("gpu.GridWrite")    ? sem::EntryParameter::Kind::GridWrite
                      : named("gpu.AtomicSpan") ? sem::EntryParameter::Kind::AtomicSpan
                                                : sem::EntryParameter::Kind::UnsafeGridWrite;
        mapped.host = sem_.types.span(element, true);
        return true;
    }
    if (t.kind == sem::TypeKind::Record && named("gpu.GridChunks")) {
        auto element = t.arguments.size() == 2 ? t.arguments[0].type : sem::TypeId{};
        if (!plain(element)) {
            return invalid("E0600", "gpu.GridChunks elements must be plain data, not '" +
                                        (element ? sem_.types[element].name : std::string("?")) +
                                        "'");
        }
        const auto& size = t.arguments[1].size;
        if ((size.parameter && !deferred) || (!size.parameter && size.value < 1)) {
            return invalid("E0600", "a chunk holds at least one element");
        }
        mapped.kind = sem::EntryParameter::Kind::GridChunks;
        mapped.host = sem_.types.span(element, true);
        mapped.count = size.value;
        mapped.count_parameter = size.parameter;
        return true;
    }
    if (t.kind == sem::TypeKind::Record &&
        (named("tile.GroupTile") || named("tile.GroupTileRead"))) {
        if (named("tile.GroupTileRead")) {
            return invalid("E0600", "a group tile starts in its write phase",
                           {"take tile.GroupTile<T, Rows, Columns, Stride> and move to reading "
                            "with gpu.barrier"});
        }
        auto element = t.arguments.size() == 4 ? t.arguments[0].type : sem::TypeId{};
        if (!plain(element)) {
            return invalid("E0600", "group tile elements must be plain data, not '" +
                                        (element ? sem_.types[element].name : std::string("?")) +
                                        "'");
        }
        const auto& rows = t.arguments[1].size;
        const auto& columns = t.arguments[2].size;
        const auto& stride = t.arguments[3].size;
        if (!rows.parameter && !columns.parameter && !stride.parameter) {
            if (auto problem = group_tile_problem(rows.value, columns.value, stride.value);
                !problem.empty()) {
                return invalid("E0600", problem, {"Stride pads each row: Stride >= Columns"});
            }
            mapped.count = rows.value * stride.value;
        } else if (!deferred) {
            return invalid("E0600", "a group tile's sizes must be known");
        }
        mapped.kind = sem::EntryParameter::Kind::GroupTile;
        mapped.argument = UINT32_MAX;
        return true;
    }
    if (t.kind == sem::TypeKind::Record && named("tile.Matrix")) {
        auto element = t.arguments.size() == 1 ? t.arguments[0].type : sem::TypeId{};
        if (!plain(element)) {
            return invalid("E0600", "tile.Matrix elements must be plain data, not '" +
                                        (element ? sem_.types[element].name : std::string("?")) +
                                        "'");
        }
        mapped.kind = sem::EntryParameter::Kind::Matrix;
        mapped.host = type;
        return true;
    }
    if (t.kind == sem::TypeKind::Record && named("tile.BlockWrite")) {
        auto element = t.arguments.size() == 5 ? t.arguments[0].type : sem::TypeId{};
        if (!plain(element)) {
            return invalid("E0600", "tile.BlockWrite elements must be plain data, not '" +
                                        (element ? sem_.types[element].name : std::string("?")) +
                                        "'");
        }
        for (size_t i = 1; i < 5; ++i) {
            const auto& size = t.arguments[i].size;
            if ((size.parameter && !deferred) || (!size.parameter && size.value < 1)) {
                return invalid("E0600", "a block holds at least one tile of one fragment");
            }
        }
        auto matrix_write = sem_.types.named("tile.MatrixWrite");
        if (!matrix_write) {
            return invalid("E0600", "tile.BlockWrite needs tile.MatrixWrite");
        }
        mapped.kind = sem::EntryParameter::Kind::BlockWrite;
        mapped.host = sem_.types.apply(matrix_write, {{element, {}}});
        return true;
    }
    if (t.kind == sem::TypeKind::Record && named("tile.RowWrite")) {
        auto element = t.arguments.size() == 1 ? t.arguments[0].type : sem::TypeId{};
        auto matrix_write = sem_.types.named("tile.MatrixWrite");
        if (!plain(element) || !matrix_write) {
            return invalid("E0600", "tile.RowWrite elements must be plain data");
        }
        mapped.kind = sem::EntryParameter::Kind::BlockWrite;
        mapped.host = sem_.types.apply(matrix_write, {{element, {}}});
        return true;
    }
    if (t.kind == sem::TypeKind::Record &&
        (named("gpu.GroupWrite") || named("gpu.GroupAtomics") || named("gpu.UnsafeGroupMemory") ||
         named("gpu.GroupRead"))) {
        if (named("gpu.GroupRead")) {
            return invalid("E0600", "group memory starts in its write or atomic phase",
                           {"take gpu.GroupWrite<T, N> and move to reading with gpu.barrier"});
        }
        auto element = t.arguments.size() == 2 ? t.arguments[0].type : sem::TypeId{};
        auto element_name = element ? sem_.types[element].name : std::string("?");
        if (!plain(element)) {
            return invalid("E0600",
                           "group memory elements must be plain data, not '" + element_name + "'");
        }
        if (named("gpu.GroupAtomics") && !atomic(element)) {
            return invalid("E0600", "gpu.GroupAtomics elements are " + std::string(atomic_types) +
                                        ", not '" + element_name + "'");
        }
        const auto& size = t.arguments[1].size;
        if ((size.parameter && !deferred) || (!size.parameter && size.value < 1)) {
            return invalid("E0600", "group memory holds at least one element",
                           {"N is the number of elements every group shares; a group may have "
                            "at most N threads"});
        }
        mapped.kind = named("gpu.GroupWrite")     ? sem::EntryParameter::Kind::GroupWrite
                      : named("gpu.GroupAtomics") ? sem::EntryParameter::Kind::GroupAtomics
                                                  : sem::EntryParameter::Kind::UnsafeGroupMemory;
        mapped.count = size.value;
        mapped.count_parameter = size.parameter;
        mapped.argument = UINT32_MAX;
        return true;
    }
    if (!plain(type)) {
        return invalid("E0600", "a kernel cannot take a value of type " + spelled,
                       {"kernels take plain data (scalars and structs, tuples, enums and fixed "
                        "arrays of them), ReadSpan<T>, gpu.GridWrite<T>, gpu.AtomicSpan<T>, "
                        "gpu.UnsafeGridWrite<T>, gpu.GridChunks<T, C> and group memory "
                        "(gpu.GroupWrite<T, N>, "
                        "gpu.GroupAtomics<T, N>, gpu.UnsafeGroupMemory<T, N>)"});
    }
    mapped.host = type;
    return true;
}
bool Collector::kernel_thread_contract(sem::TypeId thread, SourceSpan where, bool group) {
    auto& known = group ? sem_.group_info : sem_.kernel_thread;
    if (known) {
        return known == thread;
    }
    auto fields_of = [&](sem::TypeId type) -> const std::vector<sem::Field>* {
        return sem_.types[type].kind == sem::TypeKind::Record ? &sem_.types.record(type).fields
                                                              : nullptr;
    };
    bool valid = cfg::thread_info_contract(thread, sem::builtin(mir::Builtin::U32), fields_of);
    if (!valid) {
        c_.diagnostics.error("E0901", where,
                             std::string(group ? "gpu.GroupInfo" : "gpu.ThreadInfo") +
                                 " differs from the compiler's contract");
    }
    return valid;
}
uint32_t Collector::group_subgroups(std::span<const NodeId> arguments, const Label& marked) {
    auto reject = [&](NodeId at, std::string message) {
        c_.diagnostics.emit({Severity::Error,
                             "E0600",
                             std::move(message),
                             node(at).span,
                             {marked},
                             {"write @kernel(.group) for 4 subgroups or "
                              "@kernel(.group(subgroups: 8)) for another count"},
                             {}});
        return 0u;
    };
    if (arguments.size() != 1) {
        return reject(arguments.back(), "@kernel takes one argument, .group");
    }
    auto value = node(arguments.front()).operand();
    auto group = [&](NodeId id) {
        return id && node(id).kind == NodeKind::Member && !node(id).base() &&
               name(node(id).name) == "group";
    };
    if (node(arguments.front()).name || !value) {
        return reject(arguments.front(), "@kernel takes .group, not a labelled argument");
    }
    if (group(value)) {
        return 4;
    }
    if (node(value).kind != NodeKind::Call || !group(node(value).callee())) {
        return reject(value, "@kernel takes .group or .group(subgroups: N)");
    }
    auto counts = c_.ast.children(value);
    if (counts.size() != 1 || name(node(counts.front()).name) != "subgroups") {
        return reject(value, ".group takes one argument, subgroups:");
    }
    auto errors = c_.diagnostics.error_count();
    auto size = resolve_size(node(counts.front()).operand());
    if (c_.diagnostics.error_count() != errors) {
        return 0;
    }
    if (size.parameter || size.value < 1 || size.value > 1024) {
        return reject(counts.front(), "a group program has 1 to 1024 subgroups");
    }
    return static_cast<uint32_t>(size.value);
}
void Collector::mark_gpu_batch() {
    auto found = type_names_.find("gpu.Batch");
    if (found == type_names_.end()) {
        return;
    }
    auto type = found->second;
    complete_type_headers(type);
    auto declaration = sem_.types[type].declaration;
    if (!declaration || c_.source_modules[source_module(declaration).value].name != "gpu") {
        return;
    }
    const auto& record = sem_.types.record(type);
    bool valid = record.scoped && sem_.types[type].parameters.empty() &&
                 record.fields.size() == 2 && record.fields[0].type == builtin(mir::Builtin::U64) &&
                 record.fields[1].type == sem_.types.span(builtin(mir::Builtin::U8), true);
    if (!valid) {
        c_.diagnostics.error("E0901", node(declaration).span,
                             "gpu.Batch differs from the compiler's contract");
        return;
    }
    sem_.types.record(type).deferred_sink = true;
    gpu_batch_ = type;
}
bool Collector::kernel_arguments(const sem::GenericParameter& parameter, sem::TypeId type) {
    if (!parameter.syntax ||
        c_.source_modules[source_module(parameter.syntax).value].name != "gpu") {
        return false;
    }
    for (const auto& kernel : sem_.entries) {
        if (kernel.stage == cfg::EntryStage::Compute && !kernel.generic &&
            kernel.arguments == type) {
            return true;
        }
    }
    return kernel_instance_arguments_.contains(type.value);
}
sem::TypeId Collector::kernel_reference(NodeId expression, sem::FunctionId target) {
    for (const auto& kernel : sem_.entries) {
        if (kernel.function != target) {
            continue;
        }
        if (kernel.stage != cfg::EntryStage::Compute) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0602",
                                 "a shader entry has no host function value",
                                 node(expression).span,
                                 {{kernel.span, "shader declared here"}},
                                 {"select its exported Metal symbol in the host application"},
                                 {}});
            return {};
        }
        info(expression).resolution = sem::Resolution::KernelReference;
        info(expression).target = target.value;
        if (!kernel.generic) {
            sem_.functions[function_.value].calls.push_back(expression);
            return info(expression).type = kernel.reference;
        }
        const auto& declaration = sem_.functions[target.value];
        auto spelled = name(declaration.name);
        if (!node(expression).generics.count) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0600",
                                 "generic kernel '" + spelled + "' needs its type arguments",
                                 node(expression).span,
                                 {{kernel.span, "kernel declared here"}},
                                 {"name an instance, such as " + spelled + "<f32>"},
                                 {}});
            return {};
        }
        auto applied = apply_signature(target, {}, expression);
        if (!applied) {
            return {};
        }
        sem::Substitution substitution;
        for (size_t i = 0; i < declaration.generics.size(); ++i) {
            substitution.emplace(declaration.generics[i].value, applied->arguments[i]);
        }
        auto arguments = sem_.types.substitute(kernel.arguments, substitution);
        if (!sem_.types.symbolic(arguments)) {
            for (size_t i = 1; i < applied->parameters.size(); ++i) {
                sem::EntryParameter mapped;
                if (!kernel_parameter(applied->parameters[i].type, node(expression).span,
                                      {kernel.span, "kernel declared here"}, false, mapped)) {
                    return {};
                }
            }
        }
        kernel_instance_arguments_.insert(arguments.value);
        info(expression).arguments = std::move(applied->arguments);
        sem_.functions[function_.value].calls.push_back(expression);
        return info(expression).type = sem_.types.substitute(kernel.reference, substitution);
    }
    return {};
}
}
