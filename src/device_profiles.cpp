#include "device_profiles.h"
#include "yugo/gpu_runtime.h"
#include <set>
#include <stdexcept>

namespace yugo {
std::string Compilation::device_identity() const {
    auto identity = module.device_identity();
    for (const auto& variant : device_variants) {
        identity += "," + variant.module.device_identity();
    }
    return identity;
}

namespace {
// Type IDs and allocation order belong to one MIR module. Compare the actual
// argument layout, including aggregates inside spans, across specializations.
class HostLayout {
    const mir::Types& left_;
    const mir::Types& right_;
    mir::LayoutTable a_, b_;
    std::set<std::pair<mir::TypeId, mir::TypeId>> seen_;

  public:
    HostLayout(const mir::Module& first, const mir::Module& other)
        : left_(first.types), right_(other.types), a_(left_, first.target),
          b_(right_, other.target) {}
    bool matches(mir::TypeId first, mir::TypeId other) {
        using Kind = mir::TypeKind;
        std::vector<std::pair<mir::TypeId, mir::TypeId>> work{{first, other}};
        while (!work.empty()) {
            auto [x, y] = work.back();
            work.pop_back();
            if (!x || !y) {
                if (x != y) {
                    return false;
                }
                continue;
            }
            if (!seen_.emplace(x, y).second) {
                continue;
            }
            auto kind = left_[x].kind;
            auto a = a_.layout(x), b = b_.layout(y);
            if (kind != right_[y].kind || left_[x].name != right_[y].name || !a || !b ||
                a->size != b->size || a->alignment != b->alignment) {
                return false;
            }
            if (kind == Kind::Record || kind == Kind::Tuple) {
                const auto& l = left_.record(x).fields;
                const auto& r = right_.record(y).fields;
                if (l.size() != r.size() || a_.field_offsets(x) != b_.field_offsets(y)) {
                    return false;
                }
                for (size_t i = 0; i < l.size(); ++i) {
                    if (l[i].name != r[i].name) {
                        return false;
                    }
                    work.emplace_back(l[i].type, r[i].type);
                }
            } else if (kind == Kind::Array) {
                if (left_.array(x).count != right_.array(y).count) {
                    return false;
                }
                work.emplace_back(left_.array(x).element, right_.array(y).element);
            } else if (kind == Kind::Span) {
                work.emplace_back(left_.span(x).element, right_.span(y).element);
            }
        }
        return true;
    }
};

bool compatible(Compilation& host, const Compilation& other,
                const std::vector<DeviceEntry>& entries) {
    const auto& first = host.module;
    const auto& next = other.module;
    auto reject = [&](SourceSpan span, std::string message) {
        host.diagnostics.emit({Severity::Error,
                               "E0622",
                               std::move(message) + " between " + first.device_target()->name +
                                   " and " + next.device_target()->name,
                               span,
                               {},
                               {"keep the same entry points and host argument types for every GPU "
                                "profile; specialize their implementations instead"},
                               {}});
        return false;
    };
    if (first.entries.size() != next.entries.size()) {
        return reject({}, "different GPU entry sets");
    }
    if (first.entries.empty()) {
        return true;
    }
    auto reflected = device::reflect(next, *other.device);
    HostLayout layout(first, next);
    for (size_t k = 0; k < entries.size(); ++k) {
        const auto& x = first.entries[k];
        const auto& y = next.entries[k];
        const auto& a = entries[k];
        const auto& b = reflected[k];
        // Group storage and full-subgroup requirements are private to an image.
        if (x.name != y.name || a.symbol != b.symbol || a.stage != b.stage ||
            a.argument_size != b.argument_size || a.argument_alignment != b.argument_alignment ||
            a.resources != b.resources || a.outputs != b.outputs ||
            x.parameters.size() != y.parameters.size() ||
            !layout.matches(x.arguments, y.arguments)) {
            return reject(x.span, "incompatible GPU interface for '" + x.name + "'");
        }
        for (size_t i = 0; i < x.parameters.size(); ++i) {
            const auto& p = x.parameters[i];
            const auto& q = y.parameters[i];
            if (p.kind != q.kind || p.argument != q.argument ||
                (p.argument != mir::EntryParameter::none && !layout.matches(p.host, q.host))) {
                return reject(x.span, "incompatible parameter " + std::to_string(i + 1) +
                                          " of GPU entry '" + x.name + "'");
            }
        }
    }
    return true;
}

// Source spans and trap tables for every image use the primary source map.
// Reject a changing loader instead of attaching one profile's locations to another.
bool same_inputs(Compilation& host, const Compilation& other) {
    if (host.sources.size() != other.sources.size()) {
        return false;
    }
    for (uint32_t i = 1; i <= host.sources.size(); ++i) {
        const auto& a = host.sources.file(FileId{i});
        const auto& b = other.sources.file(FileId{i});
        if (a.name != b.name || (a.name != "<Yugo/target.yugo>" && a.text != b.text)) {
            return false;
        }
    }
    // A resource may be used only in a secondary const-if branch. Include
    // its fingerprint and dependencies in the executable's cache record.
    for (const auto& entry : other.resources.entries) {
        if (!entry.attempted) {
            continue;
        }
        auto& primary = resource_entry(host, entry.origin, entry.request.path);
        const auto& current = primary.attempted ? primary.loaded : primary.fingerprint;
        if (!current.digest.empty() &&
            (current.digest != entry.loaded.digest || current.identity != entry.loaded.identity)) {
            return false;
        }
        if (!primary.attempted) {
            load_resource(host, entry.origin, entry.request.path, false);
            if (!host.ok() || primary.loaded.digest != entry.loaded.digest ||
                primary.loaded.identity != entry.loaded.identity) {
                return false;
            }
        }
    }
    return true;
}
} // namespace

std::unique_ptr<Compilation> detail::compile_profiles(std::vector<SourceInput> inputs,
                                                      CompileOptions options) try {
    auto profiles = std::move(options.devices);
    auto fail = [&](std::string message) {
        auto result = std::make_unique<Compilation>(options.max_errors);
        result->diagnostics.error("E0608", {}, std::move(message));
        return result;
    };
    if (profiles.size() > YUGO_GPU_MAX_IMAGES) {
        return fail("too many GPU profiles (limit " + std::to_string(YUGO_GPU_MAX_IMAGES) + ")");
    }
    auto host = options.target;
    if (auto problem = resolve_target(host); !problem.empty()) {
        return fail(problem);
    }
    std::set<std::string> names;
    for (auto& profile : profiles) {
        if (profile.name.empty() || profile.name == "none") {
            return fail("expected a GPU profile between commas; use 'none' only by itself");
        }
        if (auto problem = resolve_device_target(profile, host); !problem.empty()) {
            return fail(problem);
        }
        if (!names.insert(profile.name).second) {
            return fail("duplicate GPU profile '" + profile.name + "' after resolving aliases");
        }
    }
    std::unique_ptr<Compilation> primary;
    std::vector<DeviceEntry> entries;
    for (size_t i = 0; i < profiles.size(); ++i) {
        const auto& profile = profiles[i];
        options.devices = {profile};
        auto current = compile(i + 1 == profiles.size() ? std::move(inputs) : inputs, options);
        if (current->cancelled) {
            return current;
        }
        if (!current->ok()) {
            current->diagnostics.emit({Severity::Note,
                                       "E0608",
                                       "while compiling GPU profile " + profile.name,
                                       {},
                                       {},
                                       {},
                                       {}});
            return current;
        }
        if (!primary) {
            if (current->device) {
                entries = device::reflect(current->module, *current->device);
            }
            primary = std::move(current);
            primary->device_variants.reserve(profiles.size() - 1);
            continue;
        }
        check_cancelled(options.cancel);
        if (!same_inputs(*primary, *current)) {
            primary->diagnostics.error("E0622", {},
                                       "source or resource inputs changed while "
                                       "compiling GPU profile " +
                                           profile.name);
            return primary;
        }
        if (!compatible(*primary, *current, entries)) {
            return primary;
        }
        for (const auto& diagnostic : current->diagnostics.all()) {
            primary->diagnostics.emit(diagnostic);
        }
        for (auto& phase : current->timings) {
            primary->timings.push_back({profile.name + "/" + phase.phase, phase.milliseconds});
        }
        primary->device_variants.push_back(
            {std::move(current->module), std::move(current->device)});
    }
    primary->diagnostics.publish_warnings();
    primary->options.devices = std::move(profiles);
    return primary;
} catch (const Cancelled&) {
    auto result = std::make_unique<Compilation>(options.max_errors);
    result->cancelled = true;
    return result;
} catch (const std::bad_alloc&) {
    auto result = std::make_unique<Compilation>(options.max_errors);
    result->diagnostics.error("E0900", {}, "out of memory while combining GPU profiles");
    return result;
} catch (const std::exception& error) {
    auto result = std::make_unique<Compilation>(options.max_errors);
    result->diagnostics.error("E0901", {}, std::string("combining GPU profiles: ") + error.what());
    return result;
}
} // namespace yugo
