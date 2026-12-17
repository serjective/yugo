#include "yugo/ide.h"
#include "yugo/json.h"
#include <algorithm>
#include <functional>

namespace yugo::ide {
namespace {
constexpr size_t interface_declaration_limit = 65536;
std::string_view kind_name(NodeKind kind) {
    switch (kind) {
    case NodeKind::Function:
        return "function";
    case NodeKind::Struct:
        return "struct";
    case NodeKind::Enum:
        return "enum";
    case NodeKind::EnumCase:
        return "case";
    case NodeKind::Protocol:
        return "protocol";
    case NodeKind::Field:
        return "field";
    case NodeKind::Global:
        return "global";
    case NodeKind::Constant:
        return "constant";
    case NodeKind::AssociatedType:
        return "associatedtype";
    case NodeKind::AttributeDeclaration:
        return "attribute";
    default:
        return {};
    }
}
std::string_view access_name(uint32_t modifiers) {
    switch (access_rank(modifiers)) {
    case 0:
        return "private";
    case 1:
        return "internal";
    case 2:
        return "package";
    default:
        return "public";
    }
}
struct Entry {
    NodeId node;
    std::string_view kind;
    uint32_t access = 0;
    std::vector<Entry> members;
};
struct Collected {
    std::vector<Entry> entries;
    size_t count = 0;
    bool truncated = false;
};
void collect(const Compilation& c, NodeId id, uint32_t owner_access, unsigned minimum,
             std::vector<Entry>& out, Collected& total) {
    const auto& node = c.ast[id];
    // Associated bindings on a type are not module aliases.
    auto kind = node.kind == NodeKind::AssociatedBinding && !owner_access
                    ? std::string_view("typealias")
                    : kind_name(node.kind);
    if (kind.empty() || total.truncated) {
        return;
    }
    bool inherits = node.kind == NodeKind::EnumCase || node.kind == NodeKind::AssociatedType;
    auto access = inherits ? owner_access : node.modifiers & AccessModifiers;
    if (access_rank(access) < minimum) {
        return;
    }
    if (++total.count > interface_declaration_limit) {
        total.truncated = true;
        return;
    }
    Entry entry{id, kind, access, {}};
    if (node.kind == NodeKind::Struct || node.kind == NodeKind::Enum ||
        node.kind == NodeKind::Protocol) {
        // A protocol's requirements are part of it at its own visibility.
        for (auto member : c.ast.children(id)) {
            const auto& child = c.ast[member];
            if (node.kind == NodeKind::Protocol && child.kind == NodeKind::Function) {
                if (++total.count > interface_declaration_limit) {
                    total.truncated = true;
                    break;
                }
                entry.members.push_back({member, "function", access, {}});
                continue;
            }
            collect(c, member, access, minimum, entry.members, total);
        }
    }
    out.push_back(std::move(entry));
}
}

std::optional<std::string> module_interface(const Snapshot& snapshot, std::string_view module,
                                            const InterfaceOptions& options) {
    const auto& c = snapshot.compilation();
    const SourceModule* found = nullptr;
    for (size_t m = 1; m < c.source_modules.size(); ++m) {
        if (c.source_modules[m].name == module) {
            found = &c.source_modules[m];
        }
    }
    if (!found) {
        return std::nullopt;
    }
    unsigned minimum = options.package ? 2 : 3;
    Collected total;
    for (auto file : found->files) {
        for (auto root : snapshot.roots(file)) {
            collect(c, root, 0, minimum, total.entries, total);
        }
    }
    std::vector<std::string> reexports;
    {
        std::vector<const SourceModule*> order{found};
        for (size_t at = 0; at < order.size(); ++at) {
            for (const auto& import : order[at]->imports) {
                if (!import.syntax || !(c.ast[import.syntax].modifiers & Public) ||
                    import.target.value >= c.source_modules.size()) {
                    continue;
                }
                const auto* target = &c.source_modules[import.target.value];
                if (std::find(order.begin(), order.end(), target) == order.end()) {
                    order.push_back(target);
                    reexports.push_back(target->name);
                }
            }
        }
    }
    auto line_of = [&](NodeId id) { return c.sources.position(c.ast[id].span).line; };
    if (options.json) {
        std::function<json::Value(const Entry&)> describe = [&](const Entry& entry) {
            const auto& node = c.ast[entry.node];
            auto value = json::Value::object();
            value.set("kind", entry.kind);
            value.set("name", c.atoms.get(node.name));
            value.set("access", access_name(entry.access));
            value.set("signature", snapshot.declaration_text(entry.node));
            value.set("documentation", snapshot.documentation(entry.node));
            value.set("file", c.sources.output_name(node.span.file));
            value.set("line", line_of(entry.node));
            if (!entry.members.empty()) {
                auto members = json::Value::array();
                for (const auto& member : entry.members) {
                    members.push(describe(member));
                }
                value.set("members", std::move(members));
            }
            return value;
        };
        auto document = json::Value::object();
        document.set("schemaVersion", 1);
        document.set("kind", "yugo.interface");
        document.set("module", std::string(module));
        document.set("access", options.package ? "package" : "public");
        document.set("truncated", total.truncated);
        auto reexported = json::Value::array();
        for (const auto& name : reexports) {
            reexported.push(name);
        }
        document.set("reexports", std::move(reexported));
        auto declarations = json::Value::array();
        for (const auto& entry : total.entries) {
            declarations.push(describe(entry));
        }
        document.set("declarations", std::move(declarations));
        return document.dump() + "\n";
    }
    std::string text = "// Interface of module " + std::string(module) + " (" +
                       (options.package ? "package and public" : "public") +
                       " declarations; bodies omitted)\n";
    if (!reexports.empty()) {
        text += "\n// Also names the public declarations of:\n";
        for (const auto& name : reexports) {
            text += "public import " + name + "\n";
        }
    }
    std::function<void(const Entry&, unsigned)> print = [&](const Entry& entry, unsigned depth) {
        std::string indent(depth * 4, ' ');
        auto documentation = snapshot.documentation(entry.node);
        size_t at = 0;
        while (at < documentation.size()) {
            auto end = documentation.find('\n', at);
            auto line = documentation.substr(at, end == std::string::npos ? end : end - at);
            text += indent + (line.empty() ? "///" : "/// " + line) + "\n";
            if (end == std::string::npos) {
                break;
            }
            at = end + 1;
        }
        text += indent + snapshot.declaration_text(entry.node);
        if (entry.kind == "struct" || entry.kind == "enum" || entry.kind == "protocol") {
            if (entry.members.empty()) {
                text += " {}\n";
            } else {
                text += " {\n";
                for (const auto& member : entry.members) {
                    print(member, depth + 1);
                }
                text += indent + "}\n";
            }
        } else {
            text += "\n";
        }
    };
    for (const auto& entry : total.entries) {
        text += "\n";
        print(entry, 0);
    }
    if (total.truncated) {
        text +=
            "\n// Truncated at " + std::to_string(interface_declaration_limit) + " declarations.\n";
    }
    return text;
}
}
