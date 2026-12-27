#include "yugo/c_bindings.h"
#include "yugo/json.h"
#include <algorithm>
#include <functional>
#include <unordered_map>
#include <unordered_set>

namespace yugo::c_bindings {
bool Module::ok() const {
    return std::none_of(issues.begin(), issues.end(),
                        [](const Issue& issue) { return issue.error; });
}
bool Output::ok() const {
    return std::none_of(issues.begin(), issues.end(),
                        [](const Issue& issue) { return issue.error; });
}
bool selected(std::string_view name, const std::vector<std::string>& patterns) {
    return std::any_of(patterns.begin(), patterns.end(),
                       [&](const std::string& pattern) { return glob_match(name, pattern); });
}
bool named(std::string_view name, const std::vector<std::string>& patterns) {
    return std::any_of(patterns.begin(), patterns.end(), [&](const std::string& pattern) {
        return pattern == name && pattern.find('*') == std::string::npos;
    });
}
std::string describe(const Module& module) {
    auto location = [](const Location& source) {
        auto value = json::Value::object();
        value.set("file", source.file);
        value.set("line", source.line);
        value.set("column", source.column);
        return value;
    };
    auto result = json::Value::object();
    result.set("schema", 1);
    result.set("provider", module.provider);
    result.set("target", module.target);
    auto types = json::Value::array();
    for (size_t i = 1; i < module.types.size(); ++i) {
        const auto& type = module.types[i];
        auto entry = json::Value::object();
        entry.set("id", i);
        entry.set("kind", static_cast<unsigned>(type.kind));
        entry.set("name", type.name);
        entry.set("spelling", type.spelling);
        entry.set("bits", type.bits);
        entry.set("signed", type.signed_integer);
        entry.set("union", type.union_layout);
        entry.set("count", type.count);
        entry.set("location", location(type.location));
        entry.set("size", type.size);
        entry.set("alignment", type.alignment);
        entry.set("incomplete", type.incomplete);
        entry.set("helperOnly", type.helper_only);
        entry.set("naturalAlignment", type.natural_alignment);
        entry.set("element", type.element.value);
        entry.set("result", type.result.value);
        entry.set("variadic", type.variadic);
        if (type.stdcall) {
            entry.set("callingConvention", "stdcall");
        }
        auto parameters = json::Value::array();
        for (auto parameter : type.parameters) {
            parameters.push(parameter.value);
        }
        entry.set("parameters", std::move(parameters));
        entry.set("qualifiers", type.qualifiers);
        entry.set("unsupported", type.unsupported);
        auto fields = json::Value::array();
        for (const auto& field : type.fields) {
            auto item = json::Value::object();
            item.set("name", field.name);
            item.set("type", field.type.value);
            item.set("bitOffset", field.bit_offset);
            item.set("bitWidth", field.bit_width);
            item.set("bitfield", field.bitfield);
            item.set("flexible", field.flexible);
            item.set("anonymous", field.anonymous);
            item.set("location", location(field.location));
            fields.push(std::move(item));
        }
        entry.set("fields", std::move(fields));
        types.push(std::move(entry));
    }
    result.set("types", std::move(types));
    auto declarations = json::Value::array();
    for (const auto& declaration : module.declarations) {
        auto entry = json::Value::object();
        entry.set("name", declaration.name);
        entry.set("symbol", declaration.symbol);
        entry.set("type", declaration.type.value);
        entry.set("kind", unsigned(declaration.kind));
        entry.set("value", declaration.value);
        entry.set("inline", declaration.inline_function);
        entry.set("threadLocal", declaration.thread_local_storage);
        entry.set("location", location(declaration.location));
        declarations.push(std::move(entry));
    }
    result.set("declarations", std::move(declarations));
    auto issues = json::Value::array();
    for (const auto& issue : module.issues) {
        auto entry = json::Value::object();
        entry.set("code", issue.code);
        entry.set("message", issue.message);
        entry.set("error", issue.error);
        entry.set("file", issue.location.file);
        entry.set("line", issue.location.line);
        entry.set("column", issue.location.column);
        issues.push(std::move(entry));
    }
    result.set("issues", std::move(issues));
    auto dependencies = json::Value::array();
    for (const auto& dependency : module.dependencies) {
        auto entry = json::Value::object();
        entry.set("path", dependency.path);
        entry.set("sha256", dependency.content_hash);
        entry.set("exists", dependency.exists);
        dependencies.push(std::move(entry));
    }
    result.set("dependencies", std::move(dependencies));
    return result.dump();
}
namespace {
std::string symbol_literal(std::string_view symbol) {
    std::string result = "\"";
    static constexpr char hex[] = "0123456789abcdef";
    for (unsigned char byte : symbol) {
        if (byte == '\\' || byte == '"') {
            result += '\\';
            result += byte;
        } else if (byte < 32 || byte == 127) {
            result += std::string("\\u{") + hex[byte >> 4] + hex[byte & 15] + "}";
        } else {
            result += byte;
        }
    }
    return result + "\"";
}
std::string identifier(std::string name) {
    // C and Yugo keyword sets differ. Deterministic renaming is reported in the source map.
    static const std::unordered_set<std::string> reserved{"func",
                                                          "let",
                                                          "var",
                                                          "const",
                                                          "struct",
                                                          "union",
                                                          "enum",
                                                          "class",
                                                          "protocol",
                                                          "return",
                                                          "if",
                                                          "else",
                                                          "while",
                                                          "for",
                                                          "in",
                                                          "switch",
                                                          "case",
                                                          "default",
                                                          "break",
                                                          "continue",
                                                          "true",
                                                          "false",
                                                          "nil",
                                                          "import",
                                                          "module",
                                                          "public",
                                                          "private",
                                                          "internal",
                                                          "unsafe",
                                                          "safe",
                                                          "typealias",
                                                          "type",
                                                          "self",
                                                          "Self",
                                                          "deinit",
                                                          "init",
                                                          "defer",
                                                          "borrow",
                                                          "inout",
                                                          "consume",
                                                          "static",
                                                          "mutating",
                                                          "scoped",
                                                          "noncopyable",
                                                          "immovable",
                                                          "Int",
                                                          "UInt",
                                                          "Bool",
                                                          "Void",
                                                          "Never",
                                                          "String",
                                                          "Char",
                                                          "where",
                                                          "extension",
                                                          "guard",
                                                          "throw",
                                                          "throws",
                                                          "try",
                                                          "subscript",
                                                          "associatedtype",
                                                          "StaticString",
                                                          "i8",
                                                          "i16",
                                                          "i32",
                                                          "i64",
                                                          "u8",
                                                          "u16",
                                                          "u32",
                                                          "u64",
                                                          "f16",
                                                          "bf16",
                                                          "f32",
                                                          "f64",
                                                          "UnsafePointer",
                                                          "UnsafeMutablePointer",
                                                          "CVolatilePointer",
                                                          "CVolatileMutablePointer"};
    if (reserved.contains(name)) {
        name += "_c";
    }
    return name;
}
} // namespace
Output generate(const Module& module, const Request& request) {
    Output output;
    output.issues = module.issues;
    auto issue = [&](std::string message, Location where = {}) {
        Issue diagnostic{"E0802", std::move(message), std::move(where), true};
        if (output.issues.size() < 256) {
            output.issues.push_back(std::move(diagnostic));
        } else {
            output.issues.back() = std::move(diagnostic);
        }
    };
    if (!module.ok()) {
        return output;
    }
    if (module.types.size() > request.declaration_limit ||
        module.declarations.size() > request.declaration_limit) {
        issue("C declaration/type count exceeds the configured limit");
        return output;
    }
    bool ia32 = module.target.starts_with("i686-") || module.target.starts_with("i386-");
    bool windows = module.target.starts_with("x86_64-pc-windows-msvc") ||
                   (ia32 && module.target.find("-pc-windows-msvc") != std::string::npos);
    bool macos = module.target.find("-apple-macos") != std::string::npos ||
                 module.target.find("-apple-darwin") != std::string::npos;
    bool x86 = module.target.starts_with("x86_64-");
    bool arm = module.target.starts_with("aarch64-") || module.target.starts_with("arm64-");
    bool linux = module.target.find("linux") != std::string::npos;
    if (!((arm || x86 || ia32) && (macos || linux)) && !windows) {
        issue("C binding generation supports arm64 and x86 macOS/Linux and x86 Windows");
    }
    std::unordered_map<uint32_t, std::string> names;
    std::unordered_map<std::string, uint32_t> records;
    std::unordered_set<std::string> declaration_names;
    for (const auto& declaration : module.declarations) {
        if (declaration.kind != DeclarationKind::Alias) {
            declaration_names.insert(declaration.name);
        }
    }
    for (uint32_t i = 1; i < module.types.size(); ++i) {
        const auto& type = module.types[i];
        if (type.kind == Kind::Record) {
            names[i] = identifier(type.name);
            if (declaration_names.contains(type.name)) {
                names[i] = "c_record_" + names[i];
            }
            if (auto found = records.find(names[i]); found != records.end()) {
                const auto& previous = module.types[found->second];
                if (previous.name != type.name || previous.location.file != type.location.file ||
                    previous.location.line != type.location.line ||
                    previous.location.column != type.location.column) {
                    names[i] += "_" + std::to_string(i);
                }
            }
            records.try_emplace(names[i], i);
        }
    }
    auto vector_type = [&](TypeId id) {
        return id && id.value < module.types.size() && module.types[id.value].kind == Kind::Vector;
    };
    bool uses_vectors = false;
    std::unordered_set<uint32_t> visited;
    std::function<void(TypeId, std::string, unsigned, Location)> validate = [&](TypeId id,
                                                                                std::string chain,
                                                                                unsigned depth,
                                                                                Location where) {
        if (!id || id.value >= module.types.size() || depth > request.depth_limit) {
            issue(chain + ": invalid or excessively deep C type graph", where);
            return;
        }
        if (!visited.insert(id.value).second) {
            return;
        }
        const auto& type = module.types[id.value];
        if (!type.location.file.empty()) {
            where = type.location;
        }
        if (type.kind == Kind::Unsupported || !type.unsupported.empty()) {
            issue(chain + ": " + type.unsupported, where);
            return;
        }
        if (type.kind == Kind::Vector) {
            // A padded three-lane vector, a packed bool vector and an array
            // of the same bytes do not have the same ABI as a short vector.
            validate(type.element, chain + " -> lane", depth + 1, where);
            if (!type.element || type.element.value >= module.types.size()) {
                return;
            }
            const auto& lane = module.types[type.element.value];
            if (!arm || (lane.kind != Kind::Integer && lane.kind != Kind::Float) ||
                type.count < 2 || type.count > 16 || (type.size != 8 && type.size != 16) ||
                type.size != type.alignment || type.count * lane.bits != type.size * 8) {
                issue(chain + ": C vectors require an unpadded 64- or 128-bit ARM64 vector "
                              "of integer or floating-point lanes",
                      where);
            }
            uses_vectors = true;
        } else if (type.kind == Kind::Record) {
            for (const auto& field : type.fields) {
                if (vector_type(field.type)) {
                    issue(chain + ": vector fields in C records require a C shim", field.location);
                }
                if (field.flexible && &field != &type.fields.back()) {
                    issue(chain + " -> " + field.name +
                              ": a zero-length C array must be the trailing field",
                          field.location);
                }
                if (field.bitfield && !field.bit_width) {
                    continue; // An unnamed zero-width bitfield only affects layout.
                }
                auto field_chain =
                    chain + " -> " + (field.name.empty() ? "<anonymous>" : field.name);
                validate(field.type, field_chain, depth + 1, field.location);
            }
        } else if (type.kind == Kind::Function) {
            auto by_value = [&](TypeId value, std::string path) {
                if (value && value.value < module.types.size() &&
                    (module.types[value.value].helper_only ||
                     (module.types[value.value].kind == Kind::Record &&
                      (module.types[value.value].incomplete ||
                       std::any_of(
                           module.types[value.value].fields.begin(),
                           module.types[value.value].fields.end(),
                           [](const auto& field) { return field.flexible; }))))) {
                    issue(path + ": C-only storage must cross the boundary through a pointer or an "
                                 "authored C shim",
                          where);
                }
            };
            by_value(type.result, chain + " -> result");
            for (auto parameter : type.parameters) {
                by_value(parameter, chain + " -> parameter");
            }
            validate(type.result, chain + " -> result", depth + 1, where);
            for (size_t i = 0; i < type.parameters.size(); ++i) {
                validate(type.parameters[i], chain + " -> parameter " + std::to_string(i),
                         depth + 1, where);
            }
        } else if (type.kind == Kind::Pointer || type.kind == Kind::Array) {
            if (type.kind == Kind::Array && vector_type(type.element)) {
                issue(chain + ": arrays of C vectors require a C shim", where);
            }
            if (type.kind == Kind::Pointer && type.element &&
                type.element.value < module.types.size()) {
                const auto& pointee = module.types[type.element.value];
                if (pointee.kind == Kind::Function &&
                    (vector_type(pointee.result) ||
                     std::ranges::any_of(pointee.parameters, vector_type))) {
                    issue(chain + ": callbacks passing vectors by value require a C shim", where);
                }
            }
            validate(type.element, chain + " -> element", depth + 1, where);
        }
    };
    for (const auto& declaration : module.declarations) {
        validate(declaration.type, declaration.name, 0, declaration.location);
        if (declaration.kind == DeclarationKind::Global && declaration.type &&
            declaration.type.value < module.types.size()) {
            const auto& storage = module.types[declaration.type.value];
            bool pointer_only = storage.helper_only || storage.kind == Kind::Vector ||
                                (storage.kind == Kind::Record &&
                                 (storage.incomplete ||
                                  std::any_of(storage.fields.begin(), storage.fields.end(),
                                              [](const auto& field) { return field.flexible; }))) ||
                                (storage.kind == Kind::Array && storage.count == 0);
            if (pointer_only) {
                issue(declaration.name +
                          ": this C global requires a typed pointer-returning C shim",
                      declaration.location);
            }
        }
        if (declaration.thread_local_storage) {
            issue(declaration.name + ": C thread-local storage is not supported",
                  declaration.location);
        }
        if (declaration.inline_function && declaration.type &&
            declaration.type.value < module.types.size() &&
            module.types[declaration.type.value].variadic) {
            issue(declaration.name + ": variadic inline bodies require an authored C shim",
                  declaration.location);
        }
    }
    for (const auto& [name, id] : records) {
        validate(TypeId{id}, name, 0, module.types[id].location);
    }
    if (!output.ok()) {
        return output;
    }
    auto bounded = [&](std::string value) {
        if (value.size() > request.output_limit) {
            issue("C type spelling exceeds the configured output limit");
            return std::string("Void");
        }
        return value;
    };
    std::function<std::string(TypeId, unsigned)> spelling = [&](TypeId id,
                                                                unsigned depth) -> std::string {
        if (depth > request.depth_limit) {
            issue("C type spelling exceeds the configured depth limit");
            return "Void";
        }
        const auto& type = module.types[id.value];
        switch (type.kind) {
        case Kind::Void:
            return "Void";
        case Kind::String:
            return "StaticString";
        case Kind::Bool:
            return "Bool";
        case Kind::Integer:
            return !ia32 && type.bits == 64
                       ? (type.signed_integer ? "Int" : "UInt")
                       : (type.signed_integer ? "i" : "u") + std::to_string(type.bits);
        case Kind::Float:
            return "f" + std::to_string(type.bits);
        case Kind::Record:
            return names.at(id.value);
        case Kind::Vector:
            return bounded("simd.Vector<" + spelling(type.element, depth + 1) + ", " +
                           std::to_string(type.count) + ">");
        case Kind::Array:
            return bounded("[" + spelling(type.element, depth + 1) + "; " +
                           std::to_string(type.count) + "]");
        case Kind::Pointer: {
            const auto& element = module.types[type.element.value];
            if (element.kind == Kind::Function) {
                return spelling(type.element, depth + 1);
            }
            auto name =
                element.qualifiers & Volatile
                    ? (element.qualifiers & Const ? "CVolatilePointer" : "CVolatileMutablePointer")
                    : (element.qualifiers & Const ? "UnsafePointer" : "UnsafeMutablePointer");
            return bounded(std::string(name) + "<" + spelling(type.element, depth + 1) + ">");
        }
        case Kind::Function: {
            std::string result = type.stdcall ? "unsafe stdcall (" : "unsafe (";
            for (size_t i = 0; i < type.parameters.size(); ++i) {
                result += (i ? ", " : "") + spelling(type.parameters[i], depth + 1);
                if (result.size() > request.output_limit || !output.ok()) {
                    return bounded(std::move(result));
                }
            }
            if (type.variadic) {
                result += type.parameters.empty() ? "..." : ", ...";
            }
            return bounded(result + ") -> " + spelling(type.result, depth + 1));
        }
        default:
            return "Void";
        }
    };
    output.source =
        "// Generated by yugo-bindgen (schema 1). Target: " + module.target +
        "\n// Regenerate from the configured headers; do not edit layout facts.\nunsafe module\n";
    if (uses_vectors) {
        output.source += "import simd\n";
    }
    output.source += "@c_target(\"" +
                     std::string(ia32           ? (windows ? "x86-windows"
                                                   : macos ? "x86-macos"
                                                           : "x86-linux")
                                 : windows      ? "x86_64-windows"
                                 : x86 && macos ? "x86_64-macos"
                                 : x86          ? "x86_64-linux"
                                 : macos        ? "arm64-macos"
                                                : "arm64-linux") +
                     "\") private const __c_binding_target = true\n\n";
    auto mappings = json::Value::array();
    size_t mapped_offset = 0, mapped_line = 1;
    auto map = [&](const std::string& name, const Location& location) {
        auto item = json::Value::object();
        item.set("name", name);
        mapped_line += std::count(output.source.begin() + mapped_offset, output.source.end(), '\n');
        mapped_offset = output.source.size();
        item.set("generatedLine", mapped_line + 1);
        item.set("file", location.file);
        item.set("line", location.line);
        item.set("column", location.column);
        mappings.push(std::move(item));
        auto path = location.file;
        std::replace(path.begin(), path.end(), '\r', ' ');
        std::replace(path.begin(), path.end(), '\n', ' ');
        output.source += "// C: " + path + ":" + std::to_string(location.line) + "\n";
    };
    auto within_budget = [&]() {
        if (output.source.size() + output.helpers.size() > request.output_limit) {
            issue("generated C bindings exceed the configured output limit");
        }
        return output.ok();
    };
    std::vector<std::pair<std::string, uint32_t>> ordered(records.begin(), records.end());
    std::sort(ordered.begin(), ordered.end());
    for (const auto& [name, id] : ordered) {
        if (!within_budget()) {
            break;
        }
        const auto& type = module.types[id];
        map(name, type.location);
        bool flexible = std::any_of(type.fields.begin(), type.fields.end(),
                                    [](const auto& field) { return field.flexible; });
        if (type.helper_only || flexible) {
            output.source += "// Size describes the fixed C storage prefix.\n";
            output.source +=
                "public const " + name + "_c_size: UInt = " + std::to_string(type.size) + "\n";
            output.source += "public const " + name +
                             "_c_alignment: UInt = " + std::to_string(type.alignment) + "\n";
        }
        if (type.incomplete || type.helper_only) {
            output.source += "@c_opaque public struct " + name + " {}\n\n";
            continue;
        }
        output.source += "@repr(\"C\") @c_layout(size: " + std::to_string(type.size) +
                         ", alignment: " + std::to_string(type.alignment) +
                         ", natural_alignment: " + std::to_string(type.natural_alignment) + ")\n";
        output.source +=
            std::string("public ") + (type.union_layout ? "union " : "struct ") + name + " {\n";
        for (size_t i = 0; i < type.fields.size(); ++i) {
            if (!within_budget()) {
                break;
            }
            const auto& field = type.fields[i];
            if (field.bitfield && field.name.empty()) {
                continue;
            }
            auto field_name =
                identifier(field.name.empty() ? "anonymous_" + std::to_string(i) : field.name);
            map(field_name, field.location);
            output.source += "    @" +
                             std::string(field.bitfield   ? "c_bitfield"
                                         : field.flexible ? "c_tail"
                                                          : "c_field") +
                             "(offset: " + std::to_string(field.bit_offset / 8);
            if (field.bitfield) {
                output.source += ", bit: " + std::to_string(field.bit_offset % 8) +
                                 ", width: " + std::to_string(field.bit_width);
            }
            if (module.types[field.type.value].qualifiers & Volatile) {
                output.source += ", volatile: 1";
            }
            output.source +=
                ") public " +
                std::string(module.types[field.type.value].qualifiers & Const ? "let " : "var ") +
                field_name + ": " + spelling(field.type, 0) + "\n";
        }
        output.source += "}\n\n";
    }
    std::unordered_set<std::string> emitted;
    std::unordered_map<std::string, TypeId> aliases;
    for (const auto& declaration : module.declarations) {
        if (!within_budget()) {
            break;
        }
        auto name = identifier(declaration.name);
        if (declaration.kind == DeclarationKind::Alias &&
            declaration_names.contains(declaration.name)) {
            name = "c_type_" + name;
        }
        if (declaration.kind == DeclarationKind::Alias) {
            auto [found, inserted] = aliases.emplace(name, declaration.type);
            if (!inserted && found->second == declaration.type) {
                continue;
            }
        }
        if (declaration.kind == DeclarationKind::Alias && spelling(declaration.type, 0) == name) {
            continue;
        }
        if (!emitted.insert(name).second || records.contains(name)) {
            issue("C names collide after conversion: " + name, declaration.location);
            continue;
        }
        map(name, declaration.location);
        const auto& type = module.types[declaration.type.value];
        if (declaration.kind == DeclarationKind::Alias) {
            output.source +=
                "public typealias " + name + " = " + spelling(declaration.type, 0) + "\n";
        } else if (declaration.kind == DeclarationKind::Constant) {
            output.source += "public const " + name + ": " + spelling(declaration.type, 0) + " = " +
                             declaration.value + "\n";
        } else if (declaration.kind == DeclarationKind::Global) {
            if (type.qualifiers & Volatile) {
                output.source += "@c_volatile ";
            }
            output.source += "@extern(\"C\", name: " + symbol_literal(declaration.symbol) +
                             ") public " + (type.qualifiers & Const ? "let " : "var ") + name +
                             ": " + spelling(declaration.type, 0) + "\n";
        } else {
            output.source += std::string(type.stdcall ? "@extern(\"stdcall\", name: "
                                                      : "@extern(\"C\", name: ") +
                             symbol_literal(declaration.symbol) + ") public func " + name + "(";
            for (size_t i = 0; i < type.parameters.size(); ++i) {
                if (!within_budget()) {
                    break;
                }
                output.source += (i ? ", " : "") + std::string("_ p") + std::to_string(i) + ": " +
                                 spelling(type.parameters[i], 0);
            }
            if (type.variadic) {
                output.source += type.parameters.empty() ? "..." : ", ...";
            }
            output.source += ") -> " + spelling(type.result, 0) + "\n";
            output.helpers += declaration.helper;
        }
        output.source += "\n";
    }
    if (!output.helpers.empty()) {
        std::string includes;
        for (const auto& header : request.headers) {
            includes += "#include \"" + header + "\"\n";
        }
        output.helpers = includes + output.helpers;
    }
    auto metadata = json::Value::object();
    auto dependencies = json::Value::array();
    for (const auto& dependency : module.dependencies) {
        auto item = json::Value::object();
        item.set("path", dependency.path);
        item.set("sha256", dependency.content_hash);
        item.set("exists", dependency.exists);
        dependencies.push(std::move(item));
    }
    metadata.set("schema", 1);
    metadata.set("provider", module.provider);
    metadata.set("target", module.target);
    metadata.set("sourceMap", std::move(mappings));
    if (auto model = json::parse(describe(module), {request.output_limit, 64}).value) {
        metadata.set("model", std::move(*model));
    } else {
        issue("C binding model exceeds the configured output limit");
    }
    metadata.set("dependencies", std::move(dependencies));
    output.metadata = metadata.dump();
    if (output.source.size() + output.helpers.size() + output.metadata.size() >
        request.output_limit) {
        issue("generated C bindings exceed the configured output limit");
    }
    if (!output.ok()) {
        output.source.clear();
        output.helpers.clear();
        output.metadata.clear();
    }
    return output;
}
} // namespace yugo::c_bindings
