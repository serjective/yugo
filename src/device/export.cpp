#include "../backend/vulkan/vulkan.h"
#include "yugo/device.h"
#include "yugo/gpu_runtime.h"
#include "yugo/json.h"
#include <algorithm>
#include <cstdio>
#include <map>
#include <numeric>
#include <set>
#include <sstream>

namespace yugo::device {
namespace {
struct Argument {
    std::string name;
    uint64_t offset = 0, size = 0;
    mir::TypeId type;
    const mir::EntryParameter* parameter = nullptr;
};
std::vector<Argument> arguments(const mir::Module& module, const mir::Entry& entry,
                                mir::LayoutTable& layouts) {
    const auto& function = module.functions[entry.function.value];
    size_t fixed = entry.stage == cfg::EntryStage::Fragment ? 2 : 1;
    size_t hosts = 0;
    for (const auto& parameter : entry.parameters) {
        hosts += parameter.argument != mir::EntryParameter::none;
    }
    std::vector<Argument> result;
    for (size_t i = 0; i < entry.parameters.size(); ++i) {
        const auto& parameter = entry.parameters[i];
        if (parameter.argument == mir::EntryParameter::none) {
            continue;
        }
        Argument argument;
        argument.parameter = &parameter;
        argument.type = parameter.host;
        argument.offset =
            hosts == 1 ? 0 : layouts.field_offsets(entry.arguments).at(parameter.argument);
        argument.size = layouts.layout(parameter.host)->size;
        auto local = fixed + i + 1;
        argument.name = local < function.locals.size() ? function.locals[local].name : "";
        if (argument.name.empty() || argument.name == "_") {
            argument.name = "argument" + std::to_string(parameter.argument);
        }
        result.push_back(std::move(argument));
    }
    std::sort(result.begin(), result.end(), [](const Argument& a, const Argument& b) {
        return a.parameter->argument < b.parameter->argument;
    });
    return result;
}
const char* kind_name(const mir::EntryParameter& parameter) {
    using Kind = mir::EntryParameter::Kind;
    if (parameter.kind == Kind::TextureRead) {
        return "texture";
    }
    if (parameter.kind == Kind::BlockWrite || parameter.kind == Kind::Matrix) {
        return "matrixView";
    }
    return parameter.kind == Kind::Value ? "value" : "view";
}
bool writes(const mir::EntryParameter& parameter) {
    return parameter.view();
}
const char* interpolation_name(cfg::Interpolation interpolation) {
    switch (interpolation) {
    case cfg::Interpolation::Flat:
        return "flat";
    case cfg::Interpolation::NoPerspective:
        return "noPerspective";
    default:
        return "perspective";
    }
}
std::string identifier(std::string_view name) {
    std::string out;
    for (char c : name) {
        bool word = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9');
        if (word) {
            out += c;
        } else if (!out.empty() && out.back() != '_') {
            out += '_';
        }
    }
    while (!out.empty() && out.back() == '_') {
        out.pop_back();
    }
    if (out.empty() || (out[0] >= '0' && out[0] <= '9')) {
        out = "_" + out;
    }
    static const std::set<std::string> keywords = {
        "auto",   "bool",     "break",    "case",   "char",    "class",  "const",    "default",
        "delete", "do",       "double",   "else",   "enum",    "extern", "float",    "for",
        "goto",   "if",       "inline",   "int",    "long",    "new",    "operator", "private",
        "public", "register", "restrict", "return", "short",   "signed", "sizeof",   "static",
        "struct", "switch",   "template", "this",   "typedef", "union",  "unsigned", "virtual",
        "void",   "volatile", "while"};
    if (keywords.contains(out)) {
        out += "_";
    }
    return out;
}
std::string c_string(std::string_view text) {
    std::string out = "\"";
    for (unsigned char c : text) {
        if (c == '"' || c == '\\') {
            out += '\\';
            out += char(c);
        } else if (c < 0x20 || c >= 0x7f) {
            char escape[5];
            std::snprintf(escape, sizeof escape, "\\%03o", c);
            out += escape;
        } else {
            out += char(c);
        }
    }
    return out + "\"";
}
class CTypes {
  public:
    CTypes(const mir::Module& module, mir::LayoutTable& layouts, std::string prefix)
        : module_(module), layouts_(layouts), prefix_(std::move(prefix)) {}
    std::string type(mir::TypeId type) {
        const auto& types = module_.types;
        const auto& t = types[type];
        if (t.kind == mir::TypeKind::Bool) {
            return "uint8_t";
        }
        if (t.kind == mir::TypeKind::Char) {
            return "uint32_t";
        }
        if (t.kind == mir::TypeKind::Integer) {
            auto numeric = types.numeric(type);
            return std::string(numeric.is_signed ? "int" : "uint") + std::to_string(numeric.bits) +
                   "_t";
        }
        if (t.kind == mir::TypeKind::Float) {
            auto bits = types.numeric(type).bits;
            return bits == 32 ? "float" : bits == 64 ? "double" : "uint16_t /* 16-bit float */";
        }
        if (auto found = names_.find(type.value); found != names_.end()) {
            return found->second;
        }
        auto name = prefix_ + "_" + identifier(t.name);
        while (used_.contains(name)) {
            name += "_";
        }
        used_.insert(name);
        names_[type.value] = name;
        auto layout = *layouts_.layout(type);
        std::ostringstream body;
        if (t.kind == mir::TypeKind::Record && types.record(type).simd) {
            auto lanes = types.array(types.record(type).fields[0].type);
            body << "    YUGO_ALIGNAS(" << layout.alignment << ") " << this->type(lanes.element)
                 << " lanes[" << lanes.count << "];\n";
        } else if (t.kind == mir::TypeKind::Array) {
            auto array = types.array(type);
            body << "    " << this->type(array.element) << " items[" << array.count << "];\n";
        } else if ((t.kind == mir::TypeKind::Record || t.kind == mir::TypeKind::Tuple) &&
                   !layouts_.field_offsets(type).empty()) {
            const auto& fields = types.record(type).fields;
            auto offsets = layouts_.field_offsets(type);
            uint64_t at = 0;
            size_t padding = 0;
            std::vector<Check> checks;
            std::vector<size_t> placed(fields.size());
            std::iota(placed.begin(), placed.end(), size_t{0});
            std::stable_sort(placed.begin(), placed.end(), [&](size_t left, size_t right) {
                return offsets[left] < offsets[right];
            });
            for (auto i : placed) {
                auto size = layouts_.layout(fields[i].type)->size;
                if (!size) {
                    continue;
                }
                if (offsets[i] > at) {
                    body << "    uint8_t _pad" << padding++ << "[" << offsets[i] - at << "];\n";
                }
                auto field =
                    fields[i].name.empty() ? "_" + std::to_string(i) : identifier(fields[i].name);
                body << "    " << this->type(fields[i].type) << " " << field << ";\n";
                checks.push_back({name, field, offsets[i]});
                at = offsets[i] + size;
            }
            if (layout.size > at) {
                body << "    uint8_t _pad" << padding << "[" << layout.size - at << "];\n";
            }
            checks_ = std::move(checks);
        } else {
            body << "    YUGO_ALIGNAS(" << layout.alignment << ") uint8_t bytes[" << layout.size
                 << "];\n";
        }
        auto checks = std::exchange(checks_, {});
        declarations_ += "// " + t.name + "\ntypedef struct " + name + " {\n" + body.str() + "} " +
                         name + ";\n" + layout_check(name, layout.size, layout.alignment, checks);
        return name;
    }
    struct Check {
        std::string type, field;
        uint64_t offset;
    };
    static std::string layout_check(const std::string& name, uint64_t size, uint64_t alignment,
                                    const std::vector<Check>& checks) {
        std::string text = "YUGO_STATIC_ASSERT(sizeof(" + name + ") == " + std::to_string(size) +
                           " && YUGO_ALIGNOF(" + name + ") == " + std::to_string(alignment) +
                           ", \"layout of " + name + "\");\n";
        for (const auto& check : checks) {
            text += "YUGO_STATIC_ASSERT(offsetof(" + check.type + ", " + check.field +
                    ") == " + std::to_string(check.offset) + ", \"" + check.type + "." +
                    check.field + "\");\n";
        }
        return text;
    }
    std::string& declarations() {
        return declarations_;
    }

  private:
    const mir::Module& module_;
    mir::LayoutTable& layouts_;
    std::string prefix_;
    std::map<uint32_t, std::string> names_;
    std::set<std::string> used_;
    std::vector<Check> checks_;
    std::string declarations_;
};
}

std::string reflection_json(const mir::Module& module, const DeviceArtifacts& artifacts,
                            const Sources& sources) {
    mir::LayoutTable layouts(module.types, module.target);
    bool spirv = artifacts.api == DeviceApi::Vulkan;
    bool cuda = artifacts.api == DeviceApi::Cuda;
    auto document = json::Value::object();
    document.set("format", "yugo-gpu-reflection");
    document.set("version", 1);
    document.set("language", artifacts.language);
    auto entries = json::Value::array();
    for (size_t k = 0; k < module.entries.size(); ++k) {
        const auto& source = module.entries[k];
        const auto& reflected = artifacts.entries.at(k);
        auto entry = json::Value::object();
        entry.set("name", source.name);
        entry.set("stage", std::string(cfg::entry_stage_name(source.stage)));
        auto symbols = json::Value::object();
        symbols.set(spirv ? "vulkan" : cuda ? "cuda" : "metal", reflected.symbol);
        if (spirv) {
            entry.set("argumentAddressOffset", int(vulkan::argument_offset(source.stage)));
        }
        entry.set("symbols", std::move(symbols));
        auto fields = json::Value::array();
        for (const auto& argument : arguments(module, source, layouts)) {
            auto field = json::Value::object();
            field.set("name", argument.name);
            field.set("offset", argument.offset);
            field.set("size", argument.size);
            field.set("kind", kind_name(*argument.parameter));
            field.set("type", module.types[argument.type].name);
            if (argument.parameter->kind == mir::EntryParameter::Kind::TextureRead) {
                field.set("access", "read");
                if (spirv) {
                    field.set("set", int(vulkan::texture_set));
                    field.set("binding", int(argument.parameter->argument));
                    field.set("descriptorType", "combinedImageSampler");
                }
                field.set("format", std::string(cfg::texture_format_name(
                                        module.types.texture_format(argument.type))));
            } else if (argument.parameter->kind != mir::EntryParameter::Kind::Value) {
                field.set("access", writes(*argument.parameter) ? "write" : "read");
                auto span = module.types.span(mir::kernel_span(module.types, *argument.parameter));
                auto element = *layouts.layout(span.element);
                auto stride =
                    (element.size + element.alignment - 1) / element.alignment * element.alignment;
                field.set("elementType", module.types[span.element].name);
                field.set("elementSize", stride);
            }
            fields.push(std::move(field));
        }
        auto args = json::Value::object();
        args.set("size", reflected.argument_size);
        args.set("alignment", reflected.argument_alignment);
        args.set("fields", std::move(fields));
        entry.set("arguments", std::move(args));
        if (source.stage == cfg::EntryStage::Compute) {
            entry.set("groupCapacity", reflected.group_capacity);
            if (cuda) {
                entry.set("dynamicSharedBytes", reflected.dynamic_shared_bytes);
            }
            entry.set("fullSubgroups", reflected.full_subgroups);
            if (source.group_threads) {
                entry.set("groupThreads", source.group_threads);
            }
        } else {
            const auto& record = module.types.record(source.stage_struct);
            auto stage = json::Value::object();
            stage.set("type", module.types[source.stage_struct].name);
            stage.set("position", record.fields[source.position].name);
            auto varyings = json::Value::array();
            for (size_t v = 0; v < source.varyings.size(); ++v) {
                const auto& field = record.fields[source.varyings[v].field];
                auto varying = json::Value::object();
                varying.set("location", v);
                varying.set("name", field.name);
                varying.set("type", module.types[field.type].name);
                varying.set("interpolation", interpolation_name(source.varyings[v].interpolation));
                varyings.push(std::move(varying));
            }
            stage.set("varyings", std::move(varyings));
            entry.set("stageStruct", std::move(stage));
            if (source.stage == cfg::EntryStage::Fragment) {
                auto outputs = json::Value::array();
                for (auto components : reflected.outputs) {
                    auto output = json::Value::object();
                    output.set("components", components);
                    outputs.push(std::move(output));
                }
                entry.set("outputs", std::move(outputs));
                entry.set("discards", source.discards);
            }
        }
        entries.push(std::move(entry));
    }
    document.set("entries", std::move(entries));
    auto traps = json::Value::array();
    for (size_t i = 0; i < artifacts.sites.size(); ++i) {
        const auto& site = artifacts.sites[i];
        auto position = sources.position(site.span);
        auto trap = json::Value::object();
        trap.set("site", i);
        trap.set("file", site.span.file ? sources.output_name(site.span.file) : "<unknown>");
        trap.set("line", position.line);
        trap.set("column", position.column);
        trap.set("message", site.message);
        trap.set("assertion", site.assertion);
        traps.push(std::move(trap));
    }
    document.set("traps", std::move(traps));
    auto bindings = json::Value::object();
    if (spirv) {
        auto vk = json::Value::object();
        vk.set("arguments", "pushConstantDeviceAddress");
        vk.set("addresses", "bufferDeviceAddress");
        vk.set("trapDelivery", "terminateInvocation");
        auto sizes = json::Value::array();
        for (int i = 0; i < 3; ++i) {
            sizes.push(i);
        }
        vk.set("localSizeSpecIds", std::move(sizes));
        bindings.set("vulkan", std::move(vk));
    } else if (cuda) {
        auto ptx = json::Value::object();
        ptx.set("arguments", "byValueIfNonempty");
        ptx.set("addresses", "devicePointer");
        ptx.set("trapDelivery", "firstTrapRecord");
        auto parameters = json::Value::array();
        for (auto name : {"argumentsIfNonempty", "trapRecordAddress", "gridX", "gridY", "gridZ"}) {
            parameters.push(name);
        }
        ptx.set("parameters", std::move(parameters));
        bindings.set("cuda", std::move(ptx));
    } else {
        auto metal = json::Value::object();
        metal.set("arguments", int(YUGO_GPU_ARGUMENTS_BUFFER));
        metal.set("traps", int(YUGO_GPU_TRAP_BUFFER));
        metal.set("dispatch", int(YUGO_GPU_DISPATCH_BUFFER));
        auto constant = json::Value::object();
        constant.set("name", "yugo_traps");
        constant.set("index", int(YUGO_GPU_TRAPS_CONSTANT));
        metal.set("trapsConstant", std::move(constant));
        metal.set("addresses", "gpuAddress");
        bindings.set("metal", std::move(metal));
    }
    document.set("bindings", std::move(bindings));
    return document.dump() + "\n";
}

std::string reflection_header(const mir::Module& module, const DeviceArtifacts& artifacts,
                              const Sources& sources, const std::string& prefix) {
    mir::LayoutTable layouts(module.types, module.target);
    auto p = identifier(prefix);
    auto guard = p + "_YUGO_GPU_H";
    std::transform(guard.begin(), guard.end(), guard.begin(),
                   [](char c) { return c >= 'a' && c <= 'z' ? char(c - 'a' + 'A') : c; });
    bool spirv = artifacts.api == DeviceApi::Vulkan;
    bool cuda = artifacts.api == DeviceApi::Cuda;
    CTypes types(module, layouts, p);
    std::ostringstream entries;
    std::ostringstream table;
    std::ostringstream names;
    for (size_t k = 0; k < module.entries.size(); ++k) {
        const auto& source = module.entries[k];
        const auto& reflected = artifacts.entries.at(k);
        auto base = p + "_" + identifier(source.name);
        names << "    " << base << " = " << k << ",\n";
        table << "    {" << c_string(reflected.symbol) << ", " << int(source.stage) << ", "
              << reflected.argument_size << ", " << reflected.argument_alignment << ", "
              << reflected.outputs.size() << ", " << reflected.group_capacity << ", "
              << (reflected.full_subgroups ? 1 : 0) << "},\n";
        auto fields = arguments(module, source, layouts);
        entries << "// " << source.name << ": a "
                << (source.stage == cfg::EntryStage::Compute
                        ? std::string("kernel")
                        : std::string(cfg::entry_stage_name(source.stage)) + " function")
                << (spirv  ? ", SPIR-V entry "
                    : cuda ? ", PTX entry "
                           : ", Metal function ")
                << c_string(reflected.symbol) << ".\n";
        if (spirv) {
            entries << "#define " << base << "_ARGUMENT_ADDRESS_OFFSET "
                    << vulkan::argument_offset(source.stage) << "\n";
            for (const auto& field : fields) {
                if (field.parameter->kind == mir::EntryParameter::Kind::TextureRead) {
                    entries << "#define " << base << "_" << identifier(field.name) << "_BINDING "
                            << field.parameter->argument << "\n";
                }
            }
        }
        if (cuda) {
            entries << "#define " << base << "_DYNAMIC_SHARED_BYTES "
                    << reflected.dynamic_shared_bytes << "\n";
        }
        if (source.group_threads) {
            entries << "// A group program: dispatch groups of exactly " << source.group_threads
                    << " threads.\n#define " << base << "_GROUP_THREADS " << source.group_threads
                    << "\n";
        }
        if (!reflected.argument_size) {
            entries << "// It takes no arguments.\n";
            continue;
        }
        std::ostringstream body;
        uint64_t at = 0;
        size_t padding = 0;
        std::vector<std::pair<std::string, uint64_t>> offsets;
        std::vector<std::pair<std::string, uint64_t>> elements;
        auto placed = fields;
        std::stable_sort(placed.begin(), placed.end(),
                         [](const Argument& a, const Argument& b) { return a.offset < b.offset; });
        for (const auto& argument : placed) {
            if (!argument.size) {
                continue;
            }
            if (argument.offset > at) {
                body << "    uint8_t _pad" << padding++ << "[" << argument.offset - at << "];\n";
            }
            std::string type;
            const auto& parameter = *argument.parameter;
            if (parameter.kind == mir::EntryParameter::Kind::BlockWrite ||
                parameter.kind == mir::EntryParameter::Kind::Matrix) {
                type = "YugoMatrixView";
            } else if (parameter.kind == mir::EntryParameter::Kind::TextureRead) {
                type = "YugoTexture";
            } else if (parameter.kind != mir::EntryParameter::Kind::Value) {
                type = "YugoView";
            } else {
                type = types.type(argument.type);
            }
            std::string element;
            if (parameter.kind != mir::EntryParameter::Kind::Value &&
                parameter.kind != mir::EntryParameter::Kind::TextureRead) {
                auto span = module.types.span(mir::kernel_span(module.types, parameter));
                auto layout = *layouts.layout(span.element);
                element = types.type(span.element);
                elements.push_back({element, (layout.size + layout.alignment - 1) /
                                                 layout.alignment * layout.alignment});
            }
            auto name = identifier(argument.name);
            body << "    " << type << " " << name << "; // " << module.types[argument.type].name
                 << (parameter.kind == mir::EntryParameter::Kind::Value ? ""
                     : writes(parameter)                                ? ", written"
                                                                        : ", read")
                 << (element.empty() ? "" : ", elements " + element) << "\n";
            offsets.push_back({name, argument.offset});
            at = argument.offset + argument.size;
        }
        if (reflected.argument_size > at) {
            body << "    uint8_t _pad" << padding << "[" << reflected.argument_size - at << "];\n";
        }
        auto name = base + "_arguments";
        entries << "typedef struct " << name << " {\n"
                << body.str() << "} " << name << ";\n"
                << "YUGO_STATIC_ASSERT(sizeof(" << name << ") == " << reflected.argument_size
                << " && YUGO_ALIGNOF(" << name << ") == " << reflected.argument_alignment
                << ", \"layout of " << name << "\");\n";
        for (const auto& [field, offset] : offsets) {
            entries << "YUGO_STATIC_ASSERT(offsetof(" << name << ", " << field << ") == " << offset
                    << ", \"" << name << "." << field << "\");\n";
        }
        for (const auto& [element, stride] : elements) {
            entries << "YUGO_STATIC_ASSERT(sizeof(" << element << ") == " << stride
                    << ", \"stride of " << element << "\");\n";
        }
    }
    std::ostringstream sites;
    for (const auto& site : artifacts.sites) {
        auto position = sources.position(site.span);
        sites << "    {"
              << c_string(site.span.file ? sources.output_name(site.span.file) : "<unknown>")
              << ", " << position.line << ", " << position.column << ", " << c_string(site.message)
              << ", " << (site.assertion ? 1 : 0) << "},\n";
    }
    std::ostringstream out;
    out << "// Generated by yugoc: Yugo GPU library bindings, reflection version 1, "
        << artifacts.language << ".\n"
        << "#ifndef " << guard << "\n#define " << guard << "\n"
        << R"header(#include <stddef.h>
#include <stdint.h>

#ifndef YUGO_GPU_EXPORT_V1
#define YUGO_GPU_EXPORT_V1
#ifdef __cplusplus
#define YUGO_ALIGNAS(n) alignas(n)
#define YUGO_ALIGNOF(t) alignof(t)
#define YUGO_STATIC_ASSERT(c, m) static_assert(c, m)
#else
#define YUGO_ALIGNAS(n) _Alignas(n)
#define YUGO_ALIGNOF(t) _Alignof(t)
#define YUGO_STATIC_ASSERT(c, m) _Static_assert(c, m)
#endif
#if defined(__GNUC__)
#define YUGO_UNUSED __attribute__((unused))
#else
#define YUGO_UNUSED
#endif
enum { YUGO_STAGE_COMPUTE = 0, YUGO_STAGE_VERTEX = 1, YUGO_STAGE_FRAGMENT = 2 };
// A buffer view holds the GPU address of its first element and its element count.
typedef struct YugoView {
    uint64_t address;
    int64_t count;
} YugoView;
// A matrix view (tile.MatrixWrite): its elements and its row length.
typedef struct YugoMatrixView {
    YugoView view;
    int64_t columns;
} YugoMatrixView;
// The texture handle is followed by the level-zero dimensions.
typedef struct YugoTexture {
    uint64_t resource;
    uint32_t width;
    uint32_t height;
} YugoTexture;
typedef struct YugoTrapSlot {
    uint64_t record;
} YugoTrapSlot;
// The first trapping invocation writes the record. state: 0 none, 1 a kernel thread at
// (x, y, z), 2 a vertex (x vertex, y instance), 3 a fragment at pixel (x, y). site indexes
// the library's trap sites; kind is 0xffffffff for a trap, else an assertion's operand kind
// (0 signed, 1 unsigned, 2 Bool, 3 Char, 4 binary64, 5 binary32, 6 binary16, 7 bfloat16) with
// its operands' bits in left and right.
typedef struct YugoTrapRecord {
    uint32_t state, site, x, y, z, kind;
    uint64_t left, right;
} YugoTrapRecord;
// A kernel's grid and group extents, as dispatched.
typedef struct YugoDispatch {
    uint32_t grid[3];
    uint32_t group[3];
} YugoDispatch;
// An entry: its symbol, stage, argument struct size and alignment, color outputs
// (fragment functions), and for kernels the largest group (0: the device's) and whether
// groups must be whole 32-lane subgroups dividing the grid.
typedef struct YugoEntryInfo {
    const char* symbol;
    uint32_t stage, argument_size, argument_alignment, outputs, group_capacity, full_subgroups;
} YugoEntryInfo;
// A trap site: where it is, and its message; for an assertion (assertion = 1), the condition,
// reported as "assertion failed: <message> (left: ..., right: ...)" with the record's operands.
typedef struct YugoTrapSiteInfo {
    const char* file;
    uint32_t line, column;
    const char* message;
    uint32_t assertion;
} YugoTrapSiteInfo;
YUGO_STATIC_ASSERT(sizeof(YugoView) == 16 && sizeof(YugoMatrixView) == 24, "views");
YUGO_STATIC_ASSERT(sizeof(YugoTexture) == 16 && YUGO_ALIGNOF(YugoTexture) == 8 &&
                   offsetof(YugoTexture, width) == 8 && offsetof(YugoTexture, height) == 12,
                   "texture layout");
YUGO_STATIC_ASSERT(sizeof(YugoTrapSlot) == 8, "trap slot");
YUGO_STATIC_ASSERT(sizeof(YugoTrapRecord) == 40 && sizeof(YugoDispatch) == 24, "records");
#endif

)header";
    if (spirv) {
        out << "// Push the argument block VkDeviceAddress at the entry's byte offset.\n"
               "// Bind textures as combined image samplers. YugoTexture fields are reserved.\n"
               "// A trap ends the invocation without writing a trap record.\n"
            << "#define " << p << "_TEXTURE_SET " << vulkan::texture_set << "\n"
            << "#define " << p << "_LOCAL_SIZE_X_ID 0\n"
            << "#define " << p << "_LOCAL_SIZE_Y_ID 1\n"
            << "#define " << p << "_LOCAL_SIZE_Z_ID 2\n";
    } else if (cuda) {
        out << "// cuLaunchKernel parameters in order: argument struct by value (omit when "
               "empty),\n"
               "// uint64_t device address of a zeroed YugoTrapRecord (or 0 to discard traps),\n"
               "// uint32_t grid_x, grid_y, grid_z in threads. Round the block counts up.\n";
    } else {
        out << R"header(#ifndef YUGO_METAL_BINDINGS_V1
#define YUGO_METAL_BINDINGS_V1
// Every entry takes its argument struct at buffer 0 (none when it has no arguments). When the
// function constant `yugo_traps` (index 0) is true, buffer 1 holds a YugoTrapSlot with the GPU
// address of a zeroed YugoTrapRecord; when false nothing is bound there and a trap only ends
// its thread. Kernels read their grid from a YugoDispatch at buffer 2.
enum { YUGO_ARGUMENTS_BUFFER = 0, YUGO_TRAP_BUFFER = 1, YUGO_DISPATCH_BUFFER = 2 };
enum { YUGO_TRAPS_CONSTANT = 0 };
#endif
)header";
        out << "// Use MTLBuffer.gpuAddress plus the offset and MTLTexture.gpuResourceID.\n"
               "// Declare the views and textures with useResource.\n";
    }
    out << types.declarations() << (types.declarations().empty() ? "" : "\n") << entries.str()
        << "\n// The entries, by index.\nenum {\n"
        << names.str() << "    " << p << "_entry_count = " << module.entries.size() << "\n};\n"
        << "static const YugoEntryInfo " << p << "_entries[] YUGO_UNUSED = {\n"
        << (module.entries.empty() ? "    {0, 0, 0, 0, 0, 0, 0},\n" : table.str()) << "};\n"
        << "// The trap sites a YugoTrapRecord's site indexes.\nenum { " << p
        << "_trap_site_count = " << artifacts.sites.size() << " };\n"
        << "static const YugoTrapSiteInfo " << p << "_trap_sites[] YUGO_UNUSED = {\n"
        << (artifacts.sites.empty() ? "    {0, 0, 0, 0, 0},\n" : sites.str()) << "};\n#endif\n";
    return out.str();
}
}
