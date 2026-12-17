#include "resources_internal.h"
#include "yugo/frontend.h"
#include <algorithm>
#include <array>
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>

namespace yugo {
namespace {
bool within(const std::filesystem::path& root, const std::filesystem::path& path) {
    auto relative = path.lexically_relative(root);
    return !relative.empty() && !relative.is_absolute() &&
           std::none_of(relative.begin(), relative.end(),
                        [](const auto& part) { return part == ".."; });
}
// Resolve links first, then open the canonical relative components without following
// links again. A package directory replaced by a symlink between lookup and open
// must fail, rather than make the compiler read outside the package.
int open_resource(const std::filesystem::path& root, const std::filesystem::path& resolved) {
    constexpr int directory_flags = O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC;
    int directory = ::open(root.root_path().c_str(), directory_flags);
    if (directory < 0) {
        return -1;
    }
    for (const auto& part : root.relative_path()) {
        int opened = ::openat(directory, part.c_str(), directory_flags);
        ::close(directory);
        if (opened < 0) {
            return -1;
        }
        directory = opened;
    }
    auto relative = resolved.lexically_relative(root);
    for (auto it = relative.begin(); it != relative.end(); ++it) {
        auto next = it;
        ++next;
        int flags = O_RDONLY | O_NOFOLLOW | O_CLOEXEC;
        flags |= next == relative.end() ? O_NONBLOCK : O_DIRECTORY;
        int opened = ::openat(directory, it->c_str(), flags);
        ::close(directory);
        if (opened < 0) {
            return -1;
        }
        directory = opened;
    }
    return directory;
}
ResourceResult read_resource(const ResourceRequest& request, bool contents,
                             const std::unordered_map<uint32_t, std::filesystem::path>& roots,
                             const std::vector<std::filesystem::path>& boundaries,
                             const std::filesystem::path* module_root = nullptr) {
    ResourceResult result;
    auto fail = [&](std::string message) {
        result.error = std::move(message);
        return result;
    };
    std::filesystem::path source(request.source), path(request.path);
    if (!source.is_absolute()) {
        return fail("file embedding needs a named source file or an explicit resource provider");
    }
    if (request.path.empty() || request.path.find('\0') != std::string::npos ||
        path.is_absolute()) {
        return fail("embedded file path must be a nonempty relative path without NUL bytes");
    }
    auto root = source.parent_path();
    if (module_root) {
        root = *module_root;
    } else if (auto found = roots.find(request.scope.value); found != roots.end()) {
        root = found->second;
    } else {
        // The nearest boundary wins, so a package nested inside a --package-root keeps its
        // own root. Boundaries are canonical, so the walk starts from the canonical source
        // directory.
        std::error_code ignored;
        auto start = boundaries.empty() ? root : std::filesystem::weakly_canonical(root, ignored);
        for (auto directory = start; !directory.empty(); directory = directory.parent_path()) {
            std::error_code ec;
            if (std::find(boundaries.begin(), boundaries.end(), directory) != boundaries.end() ||
                std::filesystem::is_regular_file(directory / "yugo.toml", ec)) {
                root = directory;
                break;
            }
            if (directory == directory.parent_path()) {
                break;
            }
        }
    }
    std::error_code ec;
    if (!module_root) {
        root = std::filesystem::weakly_canonical(root, ec);
        if (ec) {
            return fail("cannot resolve embedding package root: " + ec.message());
        }
    }
    auto source_directory = std::filesystem::weakly_canonical(source.parent_path(), ec);
    if (ec) {
        return fail("cannot resolve embedding source directory: " + ec.message());
    }
    if (module_root && !within(root, source_directory)) {
        return fail("embedding source is outside module directory '" + root.string() + "'");
    }
    auto requested = (source_directory / path).lexically_normal();
    if (!within(root, requested)) {
        return fail("embedded path escapes package root '" + root.string() + "'");
    }
    auto written = (source.parent_path() / path).lexically_normal();
    result.dependencies.push_back(written.string());
    if (written != requested) {
        result.dependencies.push_back(requested.string());
    }
    auto resolved = std::filesystem::weakly_canonical(requested, ec);
    if (ec || !within(root, resolved)) {
        return fail("embedded path or symlink escapes package root '" + root.string() + "'");
    }
    result.identity = resolved.string();
    if (resolved != requested) {
        result.dependencies.push_back(resolved.string());
    }
    int fd = open_resource(root, resolved);
    if (fd < 0) {
        return fail("cannot read embedded file '" + requested.string() + "'");
    }
    struct Close {
        int fd;
        ~Close() {
            ::close(fd);
        }
    } close{fd};
    struct stat status{};
    if (::fstat(fd, &status) != 0 || !S_ISREG(status.st_mode)) {
        return fail("embedded input is not a regular file: '" + requested.string() + "'");
    }
    if (status.st_size < 0 || uint64_t(status.st_size) > request.max_bytes) {
        result.limit = true;
        return fail("embedded file exceeds the " + std::to_string(request.max_bytes) +
                    " byte limit");
    }
    Sha256 digest;
    std::string bytes;
    if (contents) {
        bytes.reserve(static_cast<size_t>(status.st_size));
    }
    std::array<char, 65536> buffer;
    for (;;) {
        check_cancelled(request.cancel);
        auto count = ::read(fd, buffer.data(), buffer.size());
        if (count < 0) {
            if (errno == EINTR) {
                continue;
            }
            return fail("failed reading embedded file '" + requested.string() + "'");
        }
        if (!count) {
            break;
        }
        if (size_t(count) > request.max_bytes - result.size) {
            result.limit = true;
            return fail("embedded file exceeds the " + std::to_string(request.max_bytes) +
                        " byte limit");
        }
        result.size += size_t(count);
        std::string_view part(buffer.data(), size_t(count));
        digest.update(part);
        if (contents) {
            bytes.append(part);
        }
    }
    // Do not retain an allocation reserved for a larger, concurrently truncated file.
    // The payload budget counts bytes, so a successful snapshot must match its size hint.
    if (result.size != static_cast<size_t>(status.st_size)) {
        return fail("embedded input changed while reading; retry");
    }
    result.digest = hex_digest(digest.finish());
    if (contents) {
        result.bytes = std::make_shared<const std::string>(std::move(bytes));
    }
    return result;
}
ResourceResult request_resource(const Compilation& c, const ResourceEntry& entry,
                                const ResourceRequest& request, bool contents) {
    ResourceResult result;
    if (request.path.empty() || request.path.find('\0') != std::string::npos ||
        std::filesystem::path(request.path).is_absolute()) {
        result.error = "embedded file path must be a nonempty relative path without NUL bytes";
        return result;
    }
    const auto module = c.file_scopes[entry.origin.file.value].module;
    const auto& provider = c.options.load_resource ? c.options.load_resource
                                                   : c.source_modules[module.value].load_resource;
    if (!provider) {
        result.error = "file embedding requires a resource provider in CompileOptions or the "
                       "declaring module";
        return result;
    }
    try {
        result = provider(request, contents);
    } catch (const Cancelled&) {
        throw;
    } catch (const std::exception& error) {
        result.error = std::string("resource provider failed: ") + error.what();
    }
    if (result.error.empty()) {
        if (result.size > request.max_bytes) {
            result.error =
                "embedded file exceeds the " + std::to_string(request.max_bytes) + " byte limit";
            result.limit = true;
        } else if (result.identity.empty() || result.digest.size() != 64 ||
                   (contents && (!result.bytes || result.bytes->size() != result.size ||
                                 sha256_hex(*result.bytes) != result.digest))) {
            result.error = "resource provider returned inconsistent contents or identity";
        }
    }
    if (!contents) {
        result.bytes.reset();
    }
    if (result.error.size() > 4096) {
        result.error.resize(4096);
    }
    return result;
}
} // namespace

ResourceLoader filesystem_resources(std::unordered_map<uint32_t, std::filesystem::path> roots,
                                    std::vector<std::filesystem::path> boundaries) {
    for (auto& boundary : boundaries) {
        std::error_code ec;
        auto canonical = std::filesystem::weakly_canonical(std::filesystem::absolute(boundary), ec);
        boundary = ec ? boundary.lexically_normal() : canonical;
        if (boundary.filename().empty()) {
            boundary = boundary.parent_path();
        }
    }
    return [roots = std::move(roots),
            boundaries = std::move(boundaries)](const ResourceRequest& request, bool contents) {
        return read_resource(request, contents, roots, boundaries);
    };
}
ResourceLoader detail::module_resources(std::filesystem::path canonical_directory) {
    return [directory = std::move(canonical_directory)](const ResourceRequest& request,
                                                        bool contents) {
        return read_resource(request, contents, {}, {}, &directory);
    };
}
ResourceEntry& resource_entry(Compilation& c, SourceSpan origin, std::string path) {
    auto key = std::to_string(origin.file.value) + ":" + path;
    auto [it, inserted] = c.resources.by_request.try_emplace(key, c.resources.entries.size());
    if (inserted) {
        ResourceEntry entry;
        entry.origin = origin;
        entry.request.source = c.sources.file(origin.file).name;
        entry.request.path = std::move(path);
        entry.request.scope = c.source_modules[c.file_scopes[origin.file.value].module.value].scope;
        entry.request.max_bytes = c.options.resource_limits.file_bytes;
        entry.request.cancel = c.options.cancel;
        c.resources.entries.push_back(std::move(entry));
    }
    return c.resources.entries[it->second];
}
void inventory_resources(Compilation& c) {
    if (!c.ast.has_resources) {
        return;
    }
    size_t remaining = c.options.resource_limits.total_bytes;
    for (uint32_t i = 1; i < c.ast.size(); ++i) {
        const auto& node = c.ast[NodeId{i}];
        if (node.kind != NodeKind::Directive || c.selection.is_inactive(node.span)) {
            continue;
        }
        auto name = c.atoms.get(node.name);
        auto arguments = c.ast.children(NodeId{i});
        if ((name != "embed_bytes" && name != "embed_string") || arguments.size() != 1) {
            continue;
        }
        const auto& value = c.ast[c.ast[arguments[0]].operand()];
        if (value.kind != NodeKind::String || c.ast[arguments[0]].name) {
            continue;
        }
        auto& entry = resource_entry(c, value.span, std::string(c.atoms.get(value.name)));
        if (c.options.validation && entry.fingerprint.digest.empty() &&
            entry.fingerprint.error.empty()) {
            auto request = entry.request;
            request.max_bytes = std::min(request.max_bytes, remaining);
            entry.fingerprint = request_resource(c, entry, request, false);
            remaining -= std::min(remaining, entry.fingerprint.size);
        }
    }
    c.resources.inventoried = true;
}
BlobId load_resource(Compilation& c, SourceSpan origin, std::string path, bool text) {
    auto& entry = resource_entry(c, origin, std::move(path));
    if (!entry.attempted) {
        entry.attempted = true;
        auto& result = entry.loaded;
        auto fingerprint = entry.fingerprint;
        if (fingerprint.digest.empty()) {
            fingerprint = request_resource(c, entry, entry.request, false);
        }
        result = fingerprint;
        if (result.error.empty()) {
            // Module providers can use independent virtual filesystems.
            std::string module_identity;
            if (!c.options.load_resource) {
                auto module = c.file_scopes[origin.file.value].module;
                module_identity = std::to_string(module.value) + ":" + fingerprint.identity;
            }
            const auto& identity = module_identity.empty() ? fingerprint.identity : module_identity;
            if (auto found = c.resources.loaded_files.find(identity);
                found != c.resources.loaded_files.end()) {
                entry.blob = found->second;
                if (c.metaprogramming.blobs.digest(entry.blob) != result.digest) {
                    result.error = "embedded input changed during compilation; retry";
                    entry.blob = {};
                }
            } else if (result.size > c.options.resource_limits.total_bytes - c.resources.bytes) {
                result.error = "embedded files exceed the " +
                               std::to_string(c.options.resource_limits.total_bytes) +
                               " byte total limit";
                result.limit = true;
            } else {
                result = request_resource(c, entry, entry.request, true);
                if (result.error.empty() &&
                    (result.digest != fingerprint.digest ||
                     result.identity != fingerprint.identity || result.size != fingerprint.size)) {
                    result.error = "embedded input changed during compilation; retry";
                }
                if (result.error.empty()) {
                    entry.blob = c.metaprogramming.blobs.intern(result.bytes, result.digest);
                    c.resources.loaded_files.emplace(identity, entry.blob);
                    c.resources.bytes += result.size;
                    result.bytes.reset();
                }
            }
        }
    }
    if (!entry.loaded.error.empty()) {
        c.diagnostics.error(entry.loaded.limit ? "E0360" : "E0358", origin, entry.loaded.error);
        return {};
    }
    if (text && !entry.text_checked) {
        entry.text_checked = true;
        const auto& bytes = c.metaprogramming.blobs.get(entry.blob);
        for (size_t offset = 0; offset < bytes.size();) {
            check_cancelled(c.options.cancel);
            auto length = utf8_length(bytes, offset);
            if (!length) {
                entry.invalid_utf8 = offset;
                break;
            }
            offset += length;
        }
    }
    if (text && entry.invalid_utf8) {
        c.diagnostics.error("E0359", origin,
                            "embedded text is not valid UTF-8 at byte " +
                                std::to_string(*entry.invalid_utf8) +
                                "; use #embed_bytes for binary data");
        return {};
    }
    return entry.blob;
}
bool resource_key(const Compilation& c, uint32_t module, Sha256& digest) {
    bool complete = true;
    for (const auto& entry : c.resources.entries) {
        if (module && c.file_scopes[entry.origin.file.value].module.value != module) {
            continue;
        }
        const auto& result = entry.attempted ? entry.loaded : entry.fingerprint;
        auto add = [&](std::string_view text) {
            digest.update(std::to_string(text.size()) + ":");
            digest.update(text);
        };
        add(entry.request.source);
        add(entry.request.path);
        add(result.identity);
        add(result.digest);
        complete &= result.error.empty() && !result.digest.empty();
    }
    return complete;
}
std::vector<std::string> resource_dependencies(const Compilation& c) {
    std::vector<std::string> result;
    for (const auto& entry : c.resources.entries) {
        if (entry.attempted) {
            result.insert(result.end(), entry.loaded.dependencies.begin(),
                          entry.loaded.dependencies.end());
        }
    }
    std::sort(result.begin(), result.end());
    result.erase(std::unique(result.begin(), result.end()), result.end());
    return result;
}
bool resources_current(const Compilation& c) {
    for (const auto& entry : c.resources.entries) {
        if (!entry.attempted) {
            continue;
        }
        auto request = entry.request;
        request.cancel = nullptr;
        auto now = request_resource(c, entry, request, false);
        if (now.digest != entry.loaded.digest || now.error != entry.loaded.error ||
            now.identity != entry.loaded.identity) {
            return false;
        }
    }
    return true;
}
} // namespace yugo
