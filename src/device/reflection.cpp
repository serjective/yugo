#include "yugo/device.h"
#include <algorithm>

namespace yugo::device {
std::vector<DeviceEntry> reflect(const mir::Module& module, const Program& program) {
    mir::LayoutTable layouts(module.types, module.target);
    std::vector<DeviceEntry> entries;
    for (size_t k = 0; k < module.entries.size(); ++k) {
        const auto& source = module.entries[k];
        DeviceEntry entry;
        entry.symbol = program.symbols.at(k);
        auto layout = layouts.layout(source.arguments).value();
        entry.argument_size = static_cast<uint32_t>(layout.size);
        entry.argument_alignment = static_cast<uint32_t>(layout.alignment);
        size_t hosts = 0;
        for (const auto& parameter : source.parameters) {
            hosts += parameter.argument != mir::EntryParameter::none;
        }
        for (const auto& parameter : source.parameters) {
            if (parameter.kind == mir::EntryParameter::Kind::Value ||
                parameter.argument == mir::EntryParameter::none) {
                continue;
            }
            uint64_t offset =
                hosts == 1 ? 0 : layouts.field_offsets(source.arguments).at(parameter.argument);
            auto element =
                layouts.layout(module.types.span(mir::kernel_span(module.types, parameter)).element)
                    .value();
            auto stride =
                (element.size + element.alignment - 1) / element.alignment * element.alignment;
            entry.resources.push_back(
                {static_cast<uint32_t>(offset), static_cast<uint32_t>(stride), parameter.view()});
        }
        entry.group_capacity = mir::group_capacity(source);
        entry.full_subgroups = mir::requires_full_subgroups(module, k);
        entries.push_back(std::move(entry));
    }
    return entries;
}
}
