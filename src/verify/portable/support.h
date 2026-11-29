#ifndef YUGO_VERIFY_PORTABLE_SUPPORT_H
#define YUGO_VERIFY_PORTABLE_SUPPORT_H
#include "yugo/sha256.h"
#include "yugo/verify.h"
#include <algorithm>
#include <atomic>
#include <fstream>
#include <set>
#include <thread>

namespace yugo::proof::portable {
inline std::vector<std::string> approved_axioms(Backend) {
    return {"HOL4.choice", "HOL4.infinity", "HOL4.extensionality"};
}
inline void parallel(size_t count, unsigned jobs, const std::function<void(size_t)>& task) {
    std::atomic<size_t> next{0};
    auto work = [&] {
        for (auto i = next.fetch_add(1); i < count; i = next.fetch_add(1)) {
            task(i);
        }
    };
    std::vector<std::jthread> threads;
    for (unsigned i = 1; i < std::min<size_t>(jobs ? jobs : 2, count); ++i) {
        threads.emplace_back(work);
    }
    work();
}
inline bool resource_failure(const ProcessResult& result) {
    return result.timed_out || result.memory_exceeded ||
           result.error == "subprocess output exceeded its capture limit";
}
inline std::string file_digest(const std::filesystem::path& path) {
    std::ifstream input(path, std::ios::binary);
    if (!input) {
        throw std::runtime_error("cannot read proof tool artifact: " + path.string());
    }
    Sha256 digest;
    char buffer[65536];
    size_t bytes = 0;
    while (input) {
        input.read(buffer, sizeof buffer);
        auto count = static_cast<size_t>(input.gcount());
        bytes += count;
        if (bytes > 1024ull * 1024 * 1024) {
            throw std::runtime_error("proof tool artifact exceeds 1 GiB");
        }
        digest.update(std::string_view(buffer, count));
    }
    if (!input.eof()) {
        throw std::runtime_error("cannot hash proof tool artifact: " + path.string());
    }
    return hex_digest(digest.finish());
}
// Tool identity includes imported compiled theories, not just the launcher version.
// This work is lazy and never performed by an ordinary compilation or solver-only run.
inline std::string tree_digest(const std::filesystem::path& root,
                               const std::set<std::string>& extensions) {
    std::vector<std::filesystem::path> files;
    size_t visited = 0;
    for (const auto& entry : std::filesystem::recursive_directory_iterator(root)) {
        if (++visited > 100000) {
            throw std::runtime_error("proof tool tree exceeds 100000 entries");
        }
        if (extensions.contains(entry.path().extension().string()) && entry.is_regular_file()) {
            files.push_back(entry.path());
        }
    }
    std::sort(files.begin(), files.end());
    Sha256 digest;
    for (const auto& path : files) {
        digest.update(path.lexically_relative(root).generic_string());
        digest.update("\n" + file_digest(path) + "\n");
    }
    return hex_digest(digest.finish());
}
}
#endif
