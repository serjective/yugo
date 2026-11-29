#include "driver_internal.h"
#include "yugo/sha256.h"
#include <filesystem>
#include <fstream>

namespace yugo {
namespace {
constexpr std::string_view marker_header = "yugo-validated-1\n";
std::string marker(std::string_view key) {
    return std::string(marker_header) + std::string(key) + "\n";
}
class FileValidationStore final : public ModuleValidation {
  public:
    explicit FileValidationStore(std::filesystem::path directory)
        : directory_(std::move(directory)) {}
    bool validated(std::string_view key) override {
        std::ifstream input(directory_ / std::string(key), std::ios::binary);
        if (!input) {
            return false;
        }
        auto expected = marker(key);
        std::string contents(expected.size() + 1, '\0');
        input.read(contents.data(), static_cast<std::streamsize>(contents.size()));
        contents.resize(static_cast<size_t>(input.gcount()));
        return contents == expected;
    }
    void record(std::string_view key) override {
        std::error_code ec;
        if (!created_) {
            std::filesystem::create_directories(directory_, ec);
            created_ = true;
        }
        std::string error;
        write_file_atomic(directory_ / std::string(key), marker(key), error);
    }

  private:
    std::filesystem::path directory_;
    bool created_ = false;
};
}
std::optional<std::string> compiler_identity(const std::string& executable) {
    if (executable.empty()) {
        return std::nullopt;
    }
    std::error_code ec;
    auto path = std::filesystem::canonical(executable, ec);
    if (ec) {
        return std::nullopt;
    }
    auto size = std::filesystem::file_size(path, ec);
    if (ec) {
        return std::nullopt;
    }
    auto time = std::filesystem::last_write_time(path, ec);
    if (ec) {
        return std::nullopt;
    }
    return path.string() + "\n" + std::to_string(size) + "\n" +
           std::to_string(static_cast<long long>(time.time_since_epoch().count()));
}
std::shared_ptr<ModuleValidation> validation_store(const std::string& executable,
                                                   const EnvironmentLookup& lookup,
                                                   const std::filesystem::path& local) {
    if (auto setting = lookup("YUGO_VALIDATION_CACHE"); setting && *setting == "off") {
        return nullptr;
    }
    auto identity = compiler_identity(executable);
    auto cache = build_cache_directory(lookup, local);
    if (!identity || !cache) {
        return nullptr;
    }
    auto compiler = sha256_hex(*identity).substr(0, 16);
    return std::make_shared<FileValidationStore>(*cache / "v1" / "validated" / compiler);
}
}
