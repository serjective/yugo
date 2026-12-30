#include "../backend/ptx/shared.h"
#include "yugo/device.h"
#include <algorithm>

namespace yugo::device {
std::vector<DeviceEntry> reflect(const mir::Module& module, const Program& program) {
    mir::LayoutTable layouts(module.types, module.target);
    const auto* target = module.device_target();
    std::vector<DeviceEntry> entries;
    for (size_t k = 0; k < module.entries.size(); ++k) {
        const auto& source = module.entries[k];
        DeviceEntry entry;
        entry.symbol = program.symbols.at(k);
        entry.stage = source.stage;
        auto layout = layouts.layout(source.arguments).value();
        entry.argument_size = static_cast<uint32_t>(layout.size);
        entry.argument_alignment = static_cast<uint32_t>(layout.alignment);
        size_t hosts = 0;
        ptx::SharedStorage storage;
        for (const auto& parameter : source.parameters) {
            hosts += parameter.argument != mir::EntryParameter::none;
            using Kind = mir::EntryParameter::Kind;
            if (target && target->api == DeviceApi::Cuda &&
                (parameter.kind == Kind::GroupWrite || parameter.kind == Kind::GroupAtomics)) {
                storage.append(module.types, layouts, parameter);
            }
        }
        entry.dynamic_shared_bytes = storage.dynamic_bytes();
        for (const auto& parameter : source.parameters) {
            if (parameter.kind == mir::EntryParameter::Kind::Value ||
                parameter.argument == mir::EntryParameter::none) {
                continue;
            }
            uint64_t offset =
                hosts == 1 ? 0 : layouts.field_offsets(source.arguments).at(parameter.argument);
            if (parameter.kind == mir::EntryParameter::Kind::TextureRead) {
                entry.resources.push_back({static_cast<uint32_t>(offset), 0, false,
                                           module.types.texture_format(parameter.device)});
                continue;
            }
            auto element =
                layouts.layout(module.types.span(mir::kernel_span(module.types, parameter)).element)
                    .value();
            auto stride =
                (element.size + element.alignment - 1) / element.alignment * element.alignment;
            entry.resources.push_back(
                {static_cast<uint32_t>(offset), static_cast<uint32_t>(stride), parameter.view()});
        }
        if (source.stage == cfg::EntryStage::Compute) {
            entry.group_capacity = mir::group_capacity(source);
            entry.full_subgroups = mir::requires_full_subgroups(module, k);
        } else if (source.stage == cfg::EntryStage::Fragment) {
            const auto& types = module.types;
            auto components = [&](mir::TypeId type) -> uint32_t {
                return types[type].kind == mir::TypeKind::Record
                           ? static_cast<uint32_t>(
                                 types.array(types.record(type).fields[0].type).count)
                           : 1;
            };
            if (types[source.output].kind != mir::TypeKind::Record ||
                types.record(source.output).simd) {
                entry.outputs.push_back(components(source.output));
            } else {
                for (const auto& field : types.record(source.output).fields) {
                    entry.outputs.push_back(components(field.type));
                }
            }
        }
        entries.push_back(std::move(entry));
    }
    return entries;
}
}
