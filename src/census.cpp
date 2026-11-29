#include "yugo/frontend.h"

#include <algorithm>
#include <string_view>

namespace yugo {
namespace {
size_t instruction_count(const mir::Function& function) {
    size_t count = 0;
    for (const auto& block : function.blocks) {
        count += block.instructions.size() + 1;
    }
    return count;
}
}

// Counts exclude type-requested destructor and frame glue, so shared counts are
// a lower bound.
EmissionCensus emission_census(const Compilation& c) {
    const auto& functions = c.module.functions;
    EmissionCensus census;
    census.units.resize(c.source_modules.size());
    for (size_t m = 0; m < c.source_modules.size(); ++m) {
        census.units[m].module = m ? c.source_modules[m].name : "(program)";
    }
    std::vector<uint8_t> shared(functions.size(), 0);
    std::vector<size_t> sizes(functions.size(), 0);
    std::vector<std::vector<uint32_t>> owned(c.source_modules.size());
    for (uint32_t f = 1; f < functions.size(); ++f) {
        const auto& function = functions[f];
        if (function.blocks.empty()) {
            continue;
        }
        sizes[f] = instruction_count(function);
        if (function.unit_kind == cfg::UnitKind::Instance) {
            shared[f] = 1;
            ++census.shared;
            census.shared_instructions += sizes[f];
            continue;
        }
        auto owner = function.owner < owned.size() ? function.owner : 0;
        owned[owner].push_back(f);
        ++census.units[owner].declarations;
        census.units[owner].declaration_instructions += sizes[f];
    }
    // The last unit that reached each shared function; unit indexes start at one here.
    std::vector<uint32_t> reached(functions.size(), 0);
    std::vector<uint8_t> witness_seen;
    std::vector<uint32_t> work;
    for (uint32_t m = 0; m < owned.size(); ++m) {
        auto& unit = census.units[m];
        witness_seen.assign(c.module.witnesses.size(), 0);
        auto enter = [&](mir::FunctionId callee) {
            auto f = callee.value;
            if (f && f < functions.size() && shared[f] && reached[f] != m + 1) {
                reached[f] = m + 1;
                ++unit.shared;
                unit.shared_instructions += sizes[f];
                work.push_back(f);
            }
        };
        auto enter_witness = [&](mir::WitnessId id) {
            std::vector<uint32_t> tables{id.value};
            while (!tables.empty()) {
                auto w = tables.back();
                tables.pop_back();
                if (!w || w >= witness_seen.size() || witness_seen[w]) {
                    continue;
                }
                witness_seen[w] = 1;
                for (auto method : c.module.witnesses[w].methods) {
                    enter(method);
                }
                for (auto ancestor : c.module.witnesses[w].ancestors) {
                    tables.push_back(ancestor.value);
                }
            }
        };
        auto scan = [&](uint32_t f) {
            for (const auto& block : functions[f].blocks) {
                for (const auto& in : block.instructions) {
                    enter(in.callee);
                    enter_witness(in.witness);
                }
            }
        };
        for (auto f : owned[m]) {
            scan(f);
        }
        while (!work.empty()) {
            auto f = work.back();
            work.pop_back();
            scan(f);
        }
        census.emitted_shared_instructions += unit.shared_instructions;
    }
    std::erase_if(census.units, [](const UnitCensus& unit) {
        return unit.declarations == 0 && unit.shared == 0;
    });
    std::stable_sort(census.units.begin(), census.units.end(),
                     [](const UnitCensus& left, const UnitCensus& right) {
                         return left.declaration_instructions + left.shared_instructions >
                                right.declaration_instructions + right.shared_instructions;
                     });
    return census;
}
}
