#include "yugo/project.h"
#include "yugo/toml.h"

#include <map>

namespace yugo::project {
namespace {
class VendorIndex final : public PackageIndex {
  public:
    VendorIndex(std::filesystem::path vendor, const Lock& lock,
                std::vector<VendoredPackage> packages)
        : vendor_(std::move(vendor)) {
        std::map<std::string, const VendoredPackage*> by_id;
        for (const auto& package : packages) {
            by_id.emplace(package.id, &package);
        }
        for (const auto& locked : lock.packages) {
            auto found = by_id.find(locked.id);
            if (found == by_id.end()) {
                continue;
            }
            Files files{vendor_ / found->second->directory, found->second->tree};
            auto source = locked.source;
            if (source.starts_with("git+")) {
                auto url =
                    source.substr(4, source.find('#') == std::string::npos ? std::string::npos
                                                                           : source.find('#') - 4);
                commits_[{normalize_source(url), locked.commit}] = files;
            } else if (source.starts_with("archive+")) {
                archives_[locked.sha256] = files;
            }
        }
    }
    std::optional<std::vector<Release>> releases(const std::string& url,
                                                 std::string& error) override {
        error = "E0532: vendor/ cannot answer a new requirement on " + url +
                "; run yugoc vendor to update it";
        return std::nullopt;
    }
    std::optional<std::string> commit(const std::string& url, const std::string& rev,
                                      std::string& error) override {
        error = "E0532: vendor/ has no commit " + rev + " of " + url + "; run yugoc vendor";
        return std::nullopt;
    }
    std::optional<std::string> manifest(const std::string& url, const std::string& commit,
                                        std::string& error) override {
        auto files = find(url, commit, error);
        if (!files) {
            return std::nullopt;
        }
        return read_file(files->root / "yugo.toml", error, 1 << 20);
    }
    std::optional<Files> fetch(const std::string& url, const std::string& commit,
                               std::string& error) override {
        return find(url, commit, error);
    }
    std::optional<Files> fetch_archive(const std::string& url, const std::string& sha256,
                                       std::string& error) override {
        auto found = archives_.find(sha256);
        if (found == archives_.end()) {
            error = "E0532: vendor/ does not contain " + url + "; run yugoc vendor";
            return std::nullopt;
        }
        return found->second;
    }

  private:
    std::optional<Files> find(const std::string& url, const std::string& commit,
                              std::string& error) {
        auto found = commits_.find({normalize_source(url), commit});
        if (found == commits_.end()) {
            error = "E0532: vendor/ does not contain " + url + " at " + commit.substr(0, 12) +
                    "; run yugoc vendor";
            return std::nullopt;
        }
        std::error_code ec;
        if (!std::filesystem::is_regular_file(found->second.root / "yugo.toml", ec)) {
            error = "E0532: " + found->second.root.string() + " is missing; run yugoc vendor";
            return std::nullopt;
        }
        return found->second;
    }
    std::filesystem::path vendor_;
    std::map<std::pair<std::string, std::string>, Files> commits_;
    std::map<std::string, Files> archives_;
};
}

std::optional<std::vector<VendoredPackage>>
read_vendor_manifest(const std::filesystem::path& vendor, std::string& error) {
    auto path = vendor / "yugo-vendor.toml";
    auto text = read_file(path, error, 4 << 20);
    if (!text) {
        return std::nullopt;
    }
    Sources sources;
    Diagnostics diagnostics(5);
    auto file = sources.add(path.string(), std::move(*text));
    auto document = toml::parse(sources, file, diagnostics);
    if (diagnostics.has_errors()) {
        error = "vendor/yugo-vendor.toml is malformed: " + diagnostics.all().front().message;
        return std::nullopt;
    }
    auto version = document.get(document.root(), "version", toml::Kind::Integer);
    if (!version || version->integer != 1) {
        error = "vendor/yugo-vendor.toml has an unknown version";
        return std::nullopt;
    }
    std::vector<VendoredPackage> packages;
    if (auto list = document.get(document.root(), "package", toml::Kind::Array)) {
        for (auto item : list->items) {
            auto id = document.get(item, "id", toml::Kind::String);
            auto directory = document.get(item, "directory", toml::Kind::String);
            auto tree = document.get(item, "tree", toml::Kind::String);
            if (!id || !directory || !tree || !unsafe_package_path(directory->string).empty() ||
                directory->string.find('/') != std::string::npos) {
                error = "vendor/yugo-vendor.toml has a malformed package entry";
                return std::nullopt;
            }
            packages.push_back({id->string, directory->string, tree->string});
        }
    }
    return packages;
}

std::string vendor_manifest_text(const std::vector<VendoredPackage>& packages) {
    toml::Writer writer;
    writer.comment("Written by yugoc vendor; the packages yugo.lock selects, copied here.");
    writer.integer("version", 1);
    for (const auto& package : packages) {
        writer.array_header({"package"});
        writer.string("id", package.id);
        writer.string("directory", package.directory);
        writer.string("tree", package.tree);
    }
    return writer.text();
}

std::unique_ptr<PackageIndex> vendor_index(const std::filesystem::path& vendor, const Lock& lock,
                                           std::vector<VendoredPackage> packages) {
    return std::make_unique<VendorIndex>(vendor, lock, std::move(packages));
}
}
