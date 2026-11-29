#include "yugo/project.h"

#include <algorithm>
#include <cctype>
#include <set>

namespace yugo::project {
namespace {
constexpr size_t block = 512;
constexpr size_t max_files = 10000;
constexpr uint64_t max_file_bytes = 16ull << 20, max_package_bytes = 64ull << 20;

std::string field(std::string_view header, size_t offset, size_t length) {
    auto text = header.substr(offset, length);
    return std::string(text.substr(0, text.find('\0')));
}
std::optional<uint64_t> number(std::string_view header, size_t offset, size_t length) {
    auto text = header.substr(offset, length);
    if (!text.empty() && (static_cast<unsigned char>(text[0]) & 0x80)) {
        uint64_t value = static_cast<unsigned char>(text[0]) & 0x7F;
        for (size_t i = 1; i < text.size(); ++i) {
            if (value > (UINT64_MAX >> 8)) {
                return std::nullopt;
            }
            value = (value << 8) | static_cast<unsigned char>(text[i]);
        }
        return value;
    }
    uint64_t value = 0;
    bool digits = false;
    for (char c : text) {
        if (c == '\0' || c == ' ') {
            if (digits) {
                break;
            }
            continue;
        }
        if (c < '0' || c > '7' || value > (UINT64_MAX >> 3)) {
            return std::nullopt;
        }
        value = value * 8 + uint64_t(c - '0');
        digits = true;
    }
    return value;
}
bool checksum_ok(std::string_view header) {
    auto stored = number(header, 148, 8);
    if (!stored) {
        return false;
    }
    uint64_t sum = 0;
    for (size_t i = 0; i < block; ++i) {
        sum += (i >= 148 && i < 156) ? uint64_t(' ') : static_cast<unsigned char>(header[i]);
    }
    return sum == *stored;
}
// pax records: "<length> <key>=<value>\n".
bool pax_records(std::string_view text, std::string& path, std::optional<uint64_t>& size) {
    while (!text.empty()) {
        auto space = text.find(' ');
        if (space == std::string_view::npos) {
            return false;
        }
        size_t length = 0;
        for (char c : text.substr(0, space)) {
            if (c < '0' || c > '9' || length > 1'000'000) {
                return false;
            }
            length = length * 10 + size_t(c - '0');
        }
        if (length <= space + 1 || length > text.size()) {
            return false;
        }
        auto record = text.substr(space + 1, length - space - 2);
        auto equals = record.find('=');
        if (equals == std::string_view::npos) {
            return false;
        }
        auto key = record.substr(0, equals), value = record.substr(equals + 1);
        if (key == "path") {
            path = std::string(value);
        } else if (key == "size") {
            uint64_t parsed = 0;
            for (char c : value) {
                if (c < '0' || c > '9' || parsed > UINT64_MAX / 10) {
                    return false;
                }
                parsed = parsed * 10 + uint64_t(c - '0');
            }
            size = parsed;
        }
        text.remove_prefix(length);
    }
    return true;
}
}

static std::optional<std::vector<TarFile>> read_tar_limits(std::string_view image,
                                                           std::string& error, size_t max_files,
                                                           uint64_t max_file_bytes,
                                                           uint64_t max_package_bytes) {
    std::vector<TarFile> files;
    std::set<std::string> directories, folded;
    uint64_t total = 0;
    std::string long_name, pax_path;
    std::optional<uint64_t> pax_size;
    size_t at = 0;
    while (true) {
        if (at + block > image.size()) {
            error = image.size() == at ? "E0555: the archive ends without its end marker"
                                       : "E0555: the archive is truncated";
            if (image.size() == at && !files.empty()) {
                break; // Some writers omit the final zero blocks.
            }
            return std::nullopt;
        }
        auto header = image.substr(at, block);
        at += block;
        if (std::all_of(header.begin(), header.end(), [](char c) { return c == '\0'; })) {
            break;
        }
        if (!checksum_ok(header)) {
            error = "E0555: the archive is not a valid tar file (bad header checksum)";
            return std::nullopt;
        }
        char type = header[156];
        auto size = number(header, 124, 12);
        if (!size) {
            error = "E0555: the archive has an invalid size field";
            return std::nullopt;
        }
        if (pax_size && type != 'x' && type != 'g') {
            size = pax_size;
        }
        auto padded = (*size + block - 1) / block * block;
        if (*size > max_package_bytes + (1 << 20) || at + padded > image.size()) {
            if (*size > max_file_bytes && (type == '0' || type == '\0' || type == '7')) {
                error = "E0556: a file in the archive is larger than " +
                        std::to_string(max_file_bytes >> 20) + " MiB";
            } else {
                error = "E0555: the archive is truncated";
            }
            return std::nullopt;
        }
        auto data = image.substr(at, size_t(*size));
        at += size_t(padded);
        if (type == 'x' || type == 'g') {
            std::string path;
            std::optional<uint64_t> record_size;
            if (!pax_records(data, path, record_size)) {
                error = "E0555: the archive has a malformed pax header";
                return std::nullopt;
            }
            if (type == 'x') {
                pax_path = path;
                pax_size = record_size;
            }
            continue;
        }
        if (type == 'L') {
            long_name = std::string(data.substr(0, data.find('\0')));
            continue;
        }
        if (type == 'K') {
            continue;
        }
        std::string path = field(header, 0, 100);
        if (field(header, 257, 5) == "ustar") {
            auto prefix = field(header, 345, 155);
            if (!prefix.empty()) {
                path = prefix + "/" + path;
            }
        }
        if (!long_name.empty()) {
            path = long_name;
        }
        if (!pax_path.empty()) {
            path = pax_path;
        }
        long_name.clear();
        pax_path.clear();
        pax_size.reset();
        while (path.starts_with("./")) {
            path.erase(0, 2);
        }
        bool directory = type == '5';
        if (directory) {
            while (path.ends_with('/')) {
                path.pop_back();
            }
            if (path.empty() || path == ".") {
                continue;
            }
        }
        if (type == '1' || type == '2') {
            error = "E0555: the archive contains a link ('" + path +
                    "'); packages contain regular files only";
            return std::nullopt;
        }
        if (!directory && type != '0' && type != '\0' && type != '7') {
            error = "E0555: the archive contains a special file ('" + path + "')";
            return std::nullopt;
        }
        if (auto problem = unsafe_package_path(path); !problem.empty()) {
            error = "E0555: the archive contains an unsafe path '" + path + "': " + problem;
            return std::nullopt;
        }
        for (auto slash = path.find('/'); slash != std::string::npos;
             slash = path.find('/', slash + 1)) {
            directories.insert(path.substr(0, slash));
        }
        if (directory) {
            directories.insert(path);
            continue;
        }
        auto lower = path;
        std::transform(lower.begin(), lower.end(), lower.begin(),
                       [](char c) { return char(std::tolower(c)); });
        if (!folded.insert(lower).second) {
            error = "E0555: the archive has two files at '" + path +
                    "' (paths that differ only in case count as one)";
            return std::nullopt;
        }
        if (*size > max_file_bytes) {
            error = "E0556: '" + path + "' in the archive is larger than " +
                    std::to_string(max_file_bytes >> 20) + " MiB";
            return std::nullopt;
        }
        total += *size;
        if (files.size() >= max_files || total > max_package_bytes) {
            error = "E0556: the archive has more than " + std::to_string(max_files) + " files or " +
                    std::to_string(max_package_bytes >> 20) + " MiB";
            return std::nullopt;
        }
        auto mode = number(header, 100, 8).value_or(0644);
        files.push_back({path, std::string(data), (mode & 0111) != 0});
    }
    for (const auto& file : files) {
        if (directories.contains(file.path)) {
            error = "E0555: '" + file.path + "' in the archive is both a file and a directory";
            return std::nullopt;
        }
    }
    if (!files.empty()) {
        auto first = files.front().path.substr(0, files.front().path.find('/'));
        bool common = std::all_of(files.begin(), files.end(), [&](const TarFile& file) {
            return file.path.size() > first.size() && file.path.starts_with(first + "/");
        });
        if (common) {
            for (auto& file : files) {
                file.path.erase(0, first.size() + 1);
            }
        }
    }
    return files;
}
std::optional<std::vector<TarFile>> read_tar(std::string_view image, std::string& error) {
    return read_tar_limits(image, error, max_files, max_file_bytes, max_package_bytes);
}
std::optional<std::vector<TarFile>> read_source_tar(std::string_view image, std::string& error) {
    return read_tar_limits(image, error, 100000, 128ull << 20, 512ull << 20);
}
}
