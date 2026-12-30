#include "conditional_declarations.h"
#include "yugo/cfg/matrix.h"
#include "yugo/gpu_profiles.h"
#include <algorithm>
#include <unordered_set>

namespace yugo {
bool DeclarationSelection::is_inactive(SourceSpan span) const {
    auto it = std::lower_bound(
        inactive.begin(), inactive.end(), span, [](SourceSpan region, SourceSpan location) {
            return region.file < location.file ||
                   (region.file == location.file && region.end <= location.begin);
        });
    return it != inactive.end() && it->file == span.file && it->begin <= span.begin &&
           span.end <= it->end;
}

namespace detail {
std::string target_module_source(const Compilation& c, TargetFlags& flags) {
    std::string text;
    // Emit the Yugo declaration and its early value together. Keep ordering stable
    // for source identities, including the interleaved numeric constants.
    auto flag = [&](std::string name, bool value) {
        if (!text.empty()) {
            text += '\n';
        }
        text += "public const " + name + (value ? " = true" : " = false");
        flags.emplace(std::move(name), value);
    };
    const auto& target = c.module.target;
    flag("is_linux", target.os == OperatingSystem::Linux);
    flag("is_macos", target.os == OperatingSystem::MacOS);
    flag("is_windows", target.os == OperatingSystem::Windows);
    flag("is_arm64", target.architecture == Architecture::Arm64);
    flag("is_x86", target.architecture == Architecture::X86);
    flag("is_x86_64", target.architecture == Architecture::X86_64);
    flag("is_riscv64", target.architecture == Architecture::RiscV64);
    flag("is_wasm32", target.is_wasm());
    flag("link_libc", target.uses_libc());
    flag("has_runtime", target.has_runtime());
    flag("has_external_runtime", target.runtime_profile.external());
    for (auto group : runtime_groups()) {
        flag("has_runtime_" + std::string(group.name), target.allows(group.feature));
    }
    for (const auto& environment : environment_table()) {
        if (!environment.constant.empty()) {
            flag(std::string(environment.constant), target.environment == environment.environment);
        }
    }
    text += "\npublic const pointer_bits = " + std::to_string(target.layout.data_pointer.bits);
    flag("little_endian", target.layout.little_endian);
    for (const auto& feature : cpu_feature_table()) {
        flag("cpu_has_" + std::string(feature.name), target.cpu_features.contains(feature.feature));
    }
    flag("cpu_has_simd", target.simd);
    text += "\npublic enum CpuFeature: u32 {";
    for (const auto& feature : cpu_feature_table()) {
        text += "\n    case " + std::string(feature.name) + " = " +
                std::to_string(static_cast<unsigned>(feature.feature));
    }
    text += "\n}";
    const auto* device = c.module.device_target();
    DeviceCapabilities none{};
    const auto& caps = device ? device->capabilities : none;
    flag("has_gpu", device);
    flag("gpu_is_simulator", c.module.gpu_is_simulator);
    flag("gpu_is_metal", device && device->api == DeviceApi::Metal);
    text += "\npublic const gpu_metal_version = " +
            std::to_string(device ? gpu::metal_version(device->name) : 0);
    flag("gpu_is_cuda", device && device->api == DeviceApi::Cuda);
    text += "\npublic const gpu_cuda_capability = " +
            std::to_string(device ? gpu::cuda_capability(device->name) : 0);
    flag("gpu_is_vulkan", device && device->api == DeviceApi::Vulkan);
    flag("gpu_has_f16", device && caps.f16);
    flag("gpu_has_bf16", device && caps.bf16);
    flag("gpu_has_f64", device && caps.f64);
    flag("gpu_has_simd_matrix", device && caps.matrix.side);
    const auto& matrix_caps = device ? caps : reference_device_capabilities();
    const auto& matrix = matrix_caps.matrix;
    text += "\npublic const gpu_matrix_side = " + std::to_string(matrix.side);
    text += "\npublic const gpu_matrix_lane_elements = " +
            std::to_string(cfg::matrix_lane_elements(matrix_caps));
    flag("gpu_matrix_exact", matrix.arithmetic != MatrixArithmetic::Bound);
    auto pair = [&](MatrixElement input, MatrixElement accumulator) {
        return cfg::matrix_supports(matrix, input, accumulator);
    };
    flag("gpu_matrix_f16", pair(MatrixElement::F16, MatrixElement::F32));
    flag("gpu_matrix_f16_accumulator", pair(MatrixElement::F16, MatrixElement::F16));
    flag("gpu_matrix_bf16", pair(MatrixElement::BF16, MatrixElement::F32));
    flag("gpu_matrix_bf16_accumulator", pair(MatrixElement::BF16, MatrixElement::BF16));
    flag("gpu_matrix_f32", pair(MatrixElement::F32, MatrixElement::F32));
    text += "\npublic const gpu_simd_width = " + std::to_string(device ? caps.simd_width : 0);
    text += "\npublic const gpu_max_group_threads = " +
            std::to_string(device ? caps.max_group_threads : 0);
    text += "\npublic const gpu_max_group_memory = " +
            std::to_string(device ? caps.max_group_memory : 0) + "\n";
    return text;
}

namespace {
// Conditions precede registration of ordinary constants and types. Only the imported
// target flags can be read here, so selection cannot depend on the names it provides.
struct Selector {
    Compilation& c;
    const TargetFlags& flags;
    std::unordered_set<uint32_t> qualifiers;

    Selector(Compilation& compilation, const TargetFlags& target_flags, FileId file)
        : c(compilation), flags(target_flags) {
        for (auto import : c.file_scopes[file.value].imports) {
            if (c.atoms.get(c.ast[import.syntax].name) == "target") {
                qualifiers.insert(import.qualifier.value);
            }
        }
    }

    std::optional<bool> condition(NodeId id, unsigned depth = 0) {
        const auto& node = c.ast[id];
        if (node.marks & Recovered) {
            return {};
        }
        if (depth >= 256) {
            c.diagnostics.error("E0366", node.span, "declaration condition exceeds 256 levels");
            return {};
        }
        if (node.kind == NodeKind::Boolean) {
            return node.op == TokenKind::True;
        }
        if (node.kind == NodeKind::Member && node.base() &&
            c.ast[node.base()].kind == NodeKind::Name) {
            const auto& base = c.ast[node.base()];
            if (base.generics.count || node.generics.count) {
                auto args = base.generics.count ? base.generics : node.generics;
                c.diagnostics.error("E0366", c.ast[c.ast.children(args).front()].span,
                                    "target flags take no generic arguments");
                return {};
            }
            if (!qualifiers.contains(base.name.value)) {
                c.diagnostics.error("E0366", base.span,
                                    "use the qualifier of an 'import target' in this file");
                return {};
            }
            auto flag = flags.find(c.atoms.get(node.name));
            if (flag != flags.end()) {
                return flag->second;
            }
            auto span = node.span;
            span.begin = node.name_offset;
            c.diagnostics.error("E0366", span,
                                "expected a Boolean target flag such as 'is_windows'");
            return {};
        }
        if (node.kind == NodeKind::Unary && node.op == TokenKind::Bang) {
            auto operand = condition(node.operand(), depth + 1);
            if (operand) {
                return !*operand;
            }
            return {};
        }
        if (node.kind == NodeKind::Binary &&
            (node.op == TokenKind::AndAnd || node.op == TokenKind::OrOr)) {
            // Validate both operands, even when the left already determines the result.
            auto lhs = condition(node.lhs(), depth + 1);
            if (!lhs) {
                return {};
            }
            auto rhs = condition(node.rhs(), depth + 1);
            if (!rhs) {
                return {};
            }
            return node.op == TokenKind::AndAnd ? *lhs && *rhs : *lhs || *rhs;
        }
        c.diagnostics.error("E0366", node.span,
                            "a declaration condition accepts only Boolean target flags, "
                            "true, false, '!', '&&', '||' and parentheses");
        return {};
    }

    // Visit arms in source order so an inactive outer arm subsumes all of its children.
    // Nesting of declarations and else chains is bounded by the parser.
    void visit(NodeId id) {
        const auto& node = c.ast[id];
        if (node.kind == NodeKind::DeclarationBlock) {
            for (auto item : c.ast.children(id)) {
                if (c.ast[item].kind != NodeKind::Import &&
                    c.ast[item].kind != NodeKind::ModuleSafety) {
                    visit(item);
                }
            }
        } else if (node.kind == NodeKind::ConditionalDeclaration) {
            auto value = c.diagnostics.full() ? std::nullopt : condition(node.condition());
            auto selected = value ? (*value ? node.body() : node.else_body()) : NodeId{};
            c.selection.branches.push_back({id, selected});
            for (auto arm : {node.body(), node.else_body()}) {
                if (!arm) {
                    continue;
                }
                if (arm == selected) {
                    visit(arm);
                } else {
                    c.selection.inactive.push_back(c.ast[arm].span);
                }
            }
        } else {
            c.selection.roots.push_back(id);
        }
    }
};
} // namespace

std::optional<bool> target_condition(Compilation& c, NodeId id, const TargetFlags& flags) {
    Selector selector{c, flags, c.ast[id].span.file};
    return selector.condition(id);
}

void select_declarations(Compilation& c, FileId file, size_t start, const TargetFlags& flags) {
    auto parsed = std::span(c.ast.declarations);
    if (c.selection.branches.empty()) {
        auto previous = parsed.first(start);
        c.selection.roots.assign(previous.begin(), previous.end());
    }
    Selector selector{c, flags, file};
    for (auto id : parsed.subspan(start)) {
        selector.visit(id);
    }
}
} // namespace detail
} // namespace yugo
