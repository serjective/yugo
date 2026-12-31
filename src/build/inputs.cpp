#include "yugo/build/graph.h"
#include "yugo/sha256.h"
#include "yugo/source_directory.h"
#include <algorithm>
#include <array>
#include <chrono>
#include <fstream>
#include <sys/stat.h>

namespace yugo::build {
namespace {
std::optional<std::string> bytes_digest(const std::filesystem::path& path, std::string& error) {
    std::ifstream in(path, std::ios::binary);
    if (!in) {
        error = "cannot read " + path.string();
        return {};
    }
    Sha256 hash;
    std::array<char, 65536> buffer;
    uint64_t bytes = 0;
    while (in) {
        in.read(buffer.data(), buffer.size());
        bytes += uint64_t(in.gcount());
        if (bytes > uint64_t{4} * 1024 * 1024 * 1024) {
            error = "build input exceeds 4 GiB";
            return {};
        }
        hash.update(std::string_view(buffer.data(), static_cast<size_t>(in.gcount())));
    }
    if (in.bad()) {
        error = "cannot read " + path.string();
        return {};
    }
    return hex_digest(hash.finish());
}
int64_t nanoseconds(const struct timespec& time) {
    return int64_t(time.tv_sec) * 1'000'000'000 + int64_t(time.tv_nsec);
}
}

DigestCache::DigestCache(std::filesystem::path file, int64_t settle_ns)
    : file_(std::move(file)), settle_ns_(settle_ns) {
    std::string error;
    auto text = file_.empty() ? std::nullopt : read_file(file_, error, 64 << 20);
    auto parsed = text ? json::parse(*text, {64 << 20, 8}).value : std::nullopt;
    const auto* files =
        parsed && parsed->integer_field("version") == 1 ? parsed->find("files") : nullptr;
    if (!files || !files->is_object()) {
        return;
    }
    for (const auto& [path, value] : files->members()) {
        const auto* fields = value.is_array() && value.size() == 6 ? &value.items() : nullptr;
        if (!fields || !(*fields)[5].is_string()) {
            continue;
        }
        Entry entry;
        auto number = [&](size_t i) { return (*fields)[i].integer().value_or(-1); };
        entry.device = uint64_t(number(0));
        entry.inode = uint64_t(number(1));
        entry.size = uint64_t(number(2));
        entry.modified = number(3);
        entry.changed = number(4);
        entry.digest = (*fields)[5].string();
        entries_.emplace(path, std::move(entry));
    }
}
std::optional<std::string> DigestCache::file_digest(const std::filesystem::path& path,
                                                    std::string& error) {
    struct stat status{};
    if (::stat(path.c_str(), &status) != 0) {
        return bytes_digest(path, error);
    }
#ifdef __APPLE__
    auto modified = nanoseconds(status.st_mtimespec), changed = nanoseconds(status.st_ctimespec);
#else
    auto modified = nanoseconds(status.st_mtim), changed = nanoseconds(status.st_ctim);
#endif
    auto key = path.string();
    {
        std::lock_guard lock(mutex_);
        if (auto found = entries_.find(key); found != entries_.end()) {
            const auto& entry = found->second;
            if (entry.device == uint64_t(status.st_dev) && entry.inode == uint64_t(status.st_ino) &&
                entry.size == uint64_t(status.st_size) && entry.modified == modified &&
                entry.changed == changed) {
                return entry.digest;
            }
        }
    }
    auto digest = bytes_digest(path, error);
    auto now = std::chrono::duration_cast<std::chrono::nanoseconds>(
                   std::chrono::system_clock::now().time_since_epoch())
                   .count();
    if (digest && now - std::max(modified, changed) >= settle_ns_) {
        std::lock_guard lock(mutex_);
        entries_[key] = {uint64_t(status.st_dev),
                         uint64_t(status.st_ino),
                         uint64_t(status.st_size),
                         modified,
                         changed,
                         *digest};
        dirty_ = true;
    }
    return digest;
}
bool DigestCache::save(std::string& error) {
    std::lock_guard lock(mutex_);
    if (file_.empty() || !dirty_) {
        return true;
    }
    auto files = json::Value::object();
    size_t kept = 0;
    for (const auto& [path, entry] : entries_) {
        std::error_code ec;
        if (++kept > 1'000'000 || !std::filesystem::exists(path, ec)) {
            continue;
        }
        auto fields = json::Value::array();
        fields.push(int64_t(entry.device));
        fields.push(int64_t(entry.inode));
        fields.push(int64_t(entry.size));
        fields.push(entry.modified);
        fields.push(entry.changed);
        fields.push(entry.digest);
        files.set(path, std::move(fields));
    }
    auto document = json::Value::object();
    document.set("version", 1);
    document.set("files", std::move(files));
    std::error_code ec;
    std::filesystem::create_directories(file_.parent_path(), ec);
    if (!write_file_atomic(file_, document.dump(), error)) {
        return false;
    }
    dirty_ = false;
    return true;
}

std::optional<std::string> content_hash(const std::filesystem::path& path, std::string& error,
                                        DigestCache* digests) {
    Sha256 hash;
    uint64_t bytes = 0;
    size_t entries = 0;
    std::set<std::filesystem::path> active;
    std::function<bool(const std::filesystem::path&, unsigned)> add;
    auto piece = [&](std::string_view value) {
        hash.update(std::to_string(value.size()));
        hash.update(":");
        hash.update(value);
    };
    add = [&](const std::filesystem::path& p, unsigned depth) {
        if (++entries > 200000 || depth > 64) {
            error = "build input inventory exceeds 200000 entries or 64 directory levels";
            return false;
        }
        std::error_code ec;
        auto status = std::filesystem::symlink_status(p, ec);
        if (status.type() == std::filesystem::file_type::not_found ||
            ec == std::errc::no_such_file_or_directory) {
            piece("missing");
            return true;
        }
        if (ec) {
            error = "cannot inspect " + p.string() + ": " + ec.message();
            return false;
        }
        if (std::filesystem::is_symlink(status)) {
            auto destination = std::filesystem::read_symlink(p, ec);
            if (ec) {
                error = "cannot read symlink " + p.string();
                return false;
            }
            piece("link:" + destination.string());
            auto canonical = std::filesystem::weakly_canonical(p, ec);
            if (ec || active.contains(canonical)) {
                error = "cyclic build input symlink: " + p.string();
                return false;
            }
            return add(canonical, depth + 1);
        }
        if (std::filesystem::is_directory(status)) {
            auto canonical = std::filesystem::weakly_canonical(p, ec);
            if (ec || !active.insert(canonical).second) {
                error = "cyclic input directory: " + p.string();
                return false;
            }
            piece("directory");
            std::vector<std::filesystem::path> children;
            for (std::filesystem::directory_iterator it(p, ec), end; !ec && it != end;
                 it.increment(ec)) {
                if (entries + children.size() >= 200000) {
                    error = "build input inventory exceeds 200000 entries";
                    return false;
                }
                children.push_back(it->path());
            }
            if (ec) {
                error = "cannot list " + p.string() + ": " + ec.message();
                return false;
            }
            std::sort(children.begin(), children.end());
            for (const auto& child : children) {
                piece(child.filename().string());
                if (!add(child, depth + 1)) {
                    return false;
                }
            }
            active.erase(canonical);
            return true;
        }
        if (!std::filesystem::is_regular_file(status)) {
            error = "build input is not a regular file or directory: " + p.string();
            return false;
        }
        piece("file");
        auto size = std::filesystem::file_size(p, ec);
        if (ec) {
            error = ec.message();
            return false;
        }
        piece(std::to_string(size));
        piece(std::to_string(unsigned(status.permissions()) & 0111));
        bytes += size;
        if (bytes > uint64_t{64} * 1024 * 1024 * 1024) {
            error = "build input exceeds 64 GiB";
            return false;
        }
        auto digest = digests ? digests->file_digest(p, error) : bytes_digest(p, error);
        if (!digest) {
            return false;
        }
        piece(*digest);
        return true;
    };
    if (!add(path, 0)) {
        return {};
    }
    return hex_digest(hash.finish());
}
std::optional<std::vector<std::string>> read_depfile(std::string_view text, std::string& error) {
    // Only the first rule contains dependencies; -MP's later rules are ignored.
    // Backslash escapes, continuations and Make's doubled dollars are decoded.
    std::vector<std::string> paths;
    std::string word;
    bool dependencies = false;
    for (size_t i = 0; i < text.size(); ++i) {
        char c = text[i];
        if (c == '\\' && i + 1 < text.size()) {
            c = text[++i];
            if (c == '\n') {
                continue;
            }
            if (c == '\r' && i + 1 < text.size() && text[i + 1] == '\n') {
                ++i;
                continue;
            }
            word += c;
        } else if (!dependencies && c == ':') {
            dependencies = true;
            word.clear();
        } else if (c == '$' && i + 1 < text.size() && text[i + 1] == '$') {
            word += '$';
            ++i;
        } else if (c == ' ' || c == '\t' || c == '\r' || c == '\n') {
            if (dependencies && !word.empty()) {
                paths.push_back(std::move(word));
                word.clear();
            }
            if (dependencies && c == '\n') {
                break;
            }
        } else {
            word += c;
        }
    }
    if (!dependencies) {
        error = "dependency file has no Make rule";
        return {};
    }
    if (!word.empty()) {
        paths.push_back(std::move(word));
    }
    if (paths.size() > 200000) {
        error = "dependency file exceeds 200000 paths";
        return {};
    }
    std::sort(paths.begin(), paths.end());
    paths.erase(std::unique(paths.begin(), paths.end()), paths.end());
    return paths;
}
}

namespace yugo::build {
namespace {
std::optional<std::string> file_digest(const std::filesystem::path& path, std::string& error) {
    std::ifstream stream(path, std::ios::binary);
    if (!stream) {
        error = "cannot read pinned input " + path.string();
        return {};
    }
    Sha256 hash;
    std::array<char, 65536> bytes;
    uint64_t count = 0;
    while (stream) {
        stream.read(bytes.data(), bytes.size());
        count += uint64_t(stream.gcount());
        if (count > (uint64_t{4} << 30)) {
            error = "pinned input exceeds 4 GiB";
            return {};
        }
        hash.update(std::string_view(bytes.data(), size_t(stream.gcount())));
    }
    if (!stream.eof()) {
        error = "cannot finish reading pinned input";
        return {};
    }
    return hex_digest(hash.finish());
}
}
bool verify_snapshot(const std::filesystem::path& root, std::string_view expected,
                     std::string& error, DigestCache* digests) {
    auto digest = [&](const std::filesystem::path& file) {
        return digests ? digests->file_digest(file, error) : file_digest(file, error);
    };
    auto path = root / "snapshot.json";
    auto hash = digest(path);
    if (!hash || (!expected.empty() && *hash != expected)) {
        if (hash) {
            error = "toolchain snapshot identity mismatch: " + path.string();
        }
        return false;
    }
    auto text = read_file(path, error, 16 << 20);
    auto document = text ? json::parse(*text, {16 << 20, 32}).value : std::nullopt;
    auto files = document ? document->find("sha256") : nullptr;
    if (!files && document) {
        files = document->find("files");
    }
    if (!files || !files->is_object() || files->size() > 200000 || files->size() == 0) {
        error = "snapshot needs a nonempty sha256/files map of pinned file hashes";
        return false;
    }
    std::error_code ec;
    auto canonical_root = std::filesystem::canonical(root, ec);
    if (ec) {
        error = ec.message();
        return false;
    }
    for (const auto& [name, pinned] : files->members()) {
        auto relative = std::filesystem::path(name);
        if (relative.empty() || relative.is_absolute() || !pinned.is_string() ||
            std::any_of(relative.begin(), relative.end(),
                        [](const auto& part) { return part == ".."; })) {
            error = "invalid pinned input path or digest";
            return false;
        }
        auto resolved = std::filesystem::canonical(root / relative, ec);
        if (ec || !resolved.string().starts_with(canonical_root.string() + "/")) {
            error = "pinned input is missing or escapes snapshot: " + name;
            return false;
        }
        auto actual = digest(resolved);
        if (!actual || *actual != pinned.string()) {
            if (actual) {
                error = "changed pinned input: " + name;
            }
            return false;
        }
    }
    return true;
}
}

namespace yugo::build {
std::optional<std::string> directory_inventory(const std::filesystem::path& path,
                                               std::string& error, DigestCache* digests) {
    std::error_code ec;
    if (!std::filesystem::exists(path, ec)) {
        return content_hash(path, error, digests);
    }
    std::vector<std::string> entries;
    for (std::filesystem::directory_iterator it(path, ec), end; !ec && it != end;
         it.increment(ec)) {
        auto name = it->path().filename().string();
        entries.push_back(std::to_string(name.size()) + ":" + name + ":" +
                          std::to_string(int(it->symlink_status(ec).type())));
        if (entries.size() > 200000) {
            error = "directory inventory exceeds 200000 entries";
            return {};
        }
    }
    if (ec) {
        error = ec.message();
        return {};
    }
    std::sort(entries.begin(), entries.end());
    Sha256 hash;
    hash.update("yugo-directory-1");
    for (const auto& entry : entries) {
        hash.update(entry);
    }
    return hex_digest(hash.finish());
}
}

namespace yugo::build {
std::string module_listing_hash(const std::vector<std::string>& members) {
    Sha256 hash;
    hash.update("yugo-members-1");
    for (const auto& name : members) {
        hash.update(std::to_string(name.size()) + ":" + name);
    }
    return hex_digest(hash.finish());
}
static std::string recursive_listing_hash(const std::vector<std::string>& files,
                                          const std::vector<std::string>& children) {
    return sha256_hex("yugo-directory-2" + module_listing_hash(files) +
                      module_listing_hash(children));
}

std::optional<std::string> input_hash(std::string_view input, std::string& error,
                                      DigestCache* digests) {
    auto after = [&](std::string_view prefix) { return std::string(input.substr(prefix.size())); };
    std::error_code ec;
    if (input.starts_with("@directory:")) {
        return directory_inventory(after("@directory:"), error, digests);
    }
    if (input.starts_with("@absent:")) {
        auto status = std::filesystem::symlink_status(after("@absent:"), ec);
        return std::string(status.type() == std::filesystem::file_type::not_found ? "missing"
                                                                                  : "present");
    }
    if (input.starts_with("@yugo-directory:")) {
        std::filesystem::path directory = after("@yugo-directory:");
        auto status = std::filesystem::symlink_status(directory, ec);
        if (status.type() == std::filesystem::file_type::not_found ||
            ec == std::errc::not_a_directory) {
            return "missing";
        }
        if (!ec && !std::filesystem::is_directory(status)) {
            return "not-a-directory";
        }
        auto listing = list_source_directory(directory, error);
        if (!listing) {
            return {};
        }
        return recursive_listing_hash(listing->files, listing->children);
    }
    if (input.starts_with("@yugo-members:")) {
        std::filesystem::path directory = after("@yugo-members:");
        if (!std::filesystem::exists(directory, ec)) {
            return std::string("missing");
        }
        if (!std::filesystem::is_directory(directory, ec)) {
            return std::string("not-a-directory");
        }
        std::vector<std::string> members;
        for (std::filesystem::directory_iterator it(directory, ec), end; !ec && it != end;
             it.increment(ec)) {
            if (it->path().extension() == ".yugo" && it->is_regular_file(ec)) {
                members.push_back(it->path().filename().string());
            }
            if (members.size() > 200000) {
                error = "module directory exceeds 200000 files";
                return {};
            }
        }
        if (ec) {
            error = "cannot list " + directory.string() + ": " + ec.message();
            return {};
        }
        std::sort(members.begin(), members.end());
        return module_listing_hash(members);
    }
    if (input.starts_with("@file:")) {
        auto path = after("@file:");
        if (!std::filesystem::exists(path, ec)) {
            return std::string("missing");
        }
        return digests ? digests->file_digest(path, error) : bytes_digest(path, error);
    }
    return content_hash(std::filesystem::path(input), error, digests);
}
std::optional<std::vector<RecordedInput>> read_dependency_record(std::string_view text,
                                                                 std::string& error) {
    auto parsed = json::parse(text, {64 << 20, 16});
    const auto& record = parsed.value;
    auto version = record ? record->integer_field("schemaVersion").value_or(0) : 0;
    if (!record || record->string_field("kind") != "yugo.dependencies" ||
        (version != 1 && version != 2)) {
        error = "not a version 1 or 2 Yugo dependency record" +
                (parsed.error.empty() ? std::string() : ": " + parsed.error);
        return {};
    }
    std::vector<RecordedInput> inputs;
    auto absolute = [](const json::Value& value) {
        return value.is_string() && std::filesystem::path(value.string()).is_absolute();
    };
    auto malformed = [&](std::string_view what) {
        error = "malformed dependency record " + std::string(what);
        return std::nullopt;
    };
    if (const auto* files = record->find("files"); files && files->is_array()) {
        for (const auto& file : files->items()) {
            const auto* path = file.find("path");
            if (!path || !absolute(*path)) {
                return malformed("file");
            }
            inputs.push_back(
                {"@file:" + path->string(), std::string(file.string_field("sha256").value_or(""))});
        }
    }
    if (const auto* directories = record->find("directories");
        directories && directories->is_array()) {
        for (const auto& directory : directories->items()) {
            const auto* path = directory.find("path");
            const auto* members = directory.find("members");
            if (!path || !absolute(*path) || !members || !members->is_array()) {
                return malformed("directory");
            }
            std::vector<std::string> names;
            for (const auto& member : members->items()) {
                if (!member.is_string()) {
                    return malformed("directory member");
                }
                names.push_back(member.string());
            }
            std::sort(names.begin(), names.end());
            if (const auto* children = directory.find("children")) {
                if (version != 2 || !children->is_array()) {
                    return malformed("directory children");
                }
                std::vector<std::string> folders;
                for (const auto& child : children->items()) {
                    if (!child.is_string()) {
                        return malformed("directory child");
                    }
                    folders.push_back(child.string());
                }
                std::sort(folders.begin(), folders.end());
                inputs.push_back(
                    {"@yugo-directory:" + path->string(), recursive_listing_hash(names, folders)});
            } else {
                inputs.push_back({"@yugo-members:" + path->string(), module_listing_hash(names)});
            }
        }
    }
    if (const auto* absent = record->find("absent"); absent && absent->is_array()) {
        for (const auto& path : absent->items()) {
            if (!absolute(path)) {
                return malformed("missing path");
            }
            inputs.push_back({"@absent:" + path.string(), "missing"});
        }
    }
    if (inputs.size() > 200000) {
        error = "dependency record exceeds 200000 inputs";
        return {};
    }
    return inputs;
}
}
