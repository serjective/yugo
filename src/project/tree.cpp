#include "tree.h"
#include "yugo/sha256.h"

#include <algorithm>
#include <cctype>
#include <fstream>

namespace yugo::project {
std::optional<std::string> tree_hash(const std::filesystem::path& root, std::string& error) {
    TreeFiles files;
    std::error_code ec;
    for (std::filesystem::recursive_directory_iterator it(root, ec), end; !ec && it != end;
         it.increment(ec)) {
        if (it->is_symlink(ec)) {
            if (it->is_directory(ec)) {
                it.disable_recursion_pending();
            }
            continue;
        }
        if (it->is_regular_file(ec)) {
            files.emplace_back(it->path().lexically_relative(root).generic_string(), it->path());
        }
    }
    if (ec) {
        error = "cannot list " + root.string() + ": " + ec.message();
        return std::nullopt;
    }
    return hash_tree_files(files, error);
}

std::optional<std::string> hash_tree_files(TreeFiles& files, std::string& error) {
    std::sort(files.begin(), files.end());
    Sha256 tree;
    tree.update("yugo-tree-1\n");
    std::vector<char> buffer(1 << 16);
    for (const auto& [name, path] : files) {
        std::ifstream in(path, std::ios::binary);
        if (!in) {
            error = "cannot read " + path.string();
            return std::nullopt;
        }
        Sha256 file;
        while (in) {
            in.read(buffer.data(), std::streamsize(buffer.size()));
            file.update(std::string_view(buffer.data(), size_t(in.gcount())));
        }
        if (in.bad()) {
            error = "failed reading " + path.string();
            return std::nullopt;
        }
        tree.update(hex_digest(file.finish()) + "  " + name + "\n");
    }
    return "yt1-sha256:" + hex_digest(tree.finish());
}

std::string normalize_source(std::string_view url) {
    std::string result;
    auto scheme_end = url.find("://");
    if (scheme_end == std::string_view::npos) {
        auto colon = url.find(':');
        if (colon == std::string_view::npos) {
            return std::string(url);
        }
        auto authority = std::string(url.substr(0, colon));
        auto at = authority.rfind('@');
        std::transform(authority.begin() + long(at == std::string::npos ? 0 : at + 1),
                       authority.end(),
                       authority.begin() + long(at == std::string::npos ? 0 : at + 1),
                       [](char c) { return char(std::tolower(c)); });
        auto path = std::string(url.substr(colon + 1));
        result = "ssh://" + authority + (path.starts_with('/') ? "" : "/") + path;
    } else {
        auto scheme = std::string(url.substr(0, scheme_end));
        std::transform(scheme.begin(), scheme.end(), scheme.begin(),
                       [](char c) { return char(std::tolower(c)); });
        auto rest = std::string(url.substr(scheme_end + 3));
        auto slash = scheme == "file" ? 0 : rest.find('/');
        auto authority = rest.substr(0, slash);
        auto at = authority.rfind('@');
        std::transform(authority.begin() + long(at == std::string::npos ? 0 : at + 1),
                       authority.end(),
                       authority.begin() + long(at == std::string::npos ? 0 : at + 1),
                       [](char c) { return char(std::tolower(c)); });
        result = scheme + "://" + authority +
                 (slash == std::string::npos ? std::string() : rest.substr(slash));
    }
    while (result.ends_with('/')) {
        result.pop_back();
    }
    if (result.ends_with(".git")) {
        result.resize(result.size() - 4);
    }
    return result;
}
}
