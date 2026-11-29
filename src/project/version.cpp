#include "yugo/project.h"

#include <algorithm>
#include <charconv>

namespace yugo::project {
namespace {
bool digits(std::string_view text) {
    return !text.empty() &&
           std::all_of(text.begin(), text.end(), [](char c) { return c >= '0' && c <= '9'; });
}
std::optional<uint64_t> numeric(std::string_view text) {
    if (!digits(text) || (text.size() > 1 && text[0] == '0')) {
        return std::nullopt;
    }
    uint64_t value = 0;
    auto result = std::from_chars(text.data(), text.data() + text.size(), value);
    if (result.ec != std::errc{} || result.ptr != text.data() + text.size()) {
        return std::nullopt;
    }
    return value;
}
bool identifier_char(char c) {
    return (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '-';
}
std::vector<std::string_view> split(std::string_view text, char separator) {
    std::vector<std::string_view> parts;
    while (true) {
        auto at = text.find(separator);
        parts.push_back(text.substr(0, at));
        if (at == std::string_view::npos) {
            return parts;
        }
        text.remove_prefix(at + 1);
    }
}
bool identifiers(std::string_view text, bool prerelease, std::vector<std::string>* out) {
    for (auto part : split(text, '.')) {
        if (part.empty() || !std::all_of(part.begin(), part.end(), identifier_char)) {
            return false;
        }
        if (prerelease && digits(part) && !numeric(part)) {
            return false;
        }
        if (out) {
            out->emplace_back(part);
        }
    }
    return true;
}
}

std::optional<Version> Version::parse(std::string_view text) {
    if (text.empty() || text.size() > 256) {
        return std::nullopt;
    }
    Version version;
    auto plus = text.find('+');
    if (plus != std::string_view::npos) {
        if (!identifiers(text.substr(plus + 1), false, nullptr)) {
            return std::nullopt;
        }
        version.build = std::string(text.substr(plus + 1));
        text = text.substr(0, plus);
    }
    auto dash = text.find('-');
    if (dash != std::string_view::npos) {
        if (!identifiers(text.substr(dash + 1), true, &version.prerelease)) {
            return std::nullopt;
        }
        text = text.substr(0, dash);
    }
    auto parts = split(text, '.');
    if (parts.size() != 3) {
        return std::nullopt;
    }
    auto major = numeric(parts[0]), minor = numeric(parts[1]), patch = numeric(parts[2]);
    if (!major || !minor || !patch) {
        return std::nullopt;
    }
    version.major = *major;
    version.minor = *minor;
    version.patch = *patch;
    return version;
}
std::string Version::text() const {
    auto result = std::to_string(major) + "." + std::to_string(minor) + "." + std::to_string(patch);
    for (size_t i = 0; i < prerelease.size(); ++i) {
        result += (i ? "." : "-") + prerelease[i];
    }
    if (!build.empty()) {
        result += "+" + build;
    }
    return result;
}
std::strong_ordering Version::operator<=>(const Version& other) const {
    if (auto order =
            std::tie(major, minor, patch) <=> std::tie(other.major, other.minor, other.patch);
        order != 0) {
        return order;
    }
    // A release follows its prereleases.
    if (prerelease.empty() || other.prerelease.empty()) {
        return prerelease.empty() <=> other.prerelease.empty();
    }
    for (size_t i = 0; i < std::min(prerelease.size(), other.prerelease.size()); ++i) {
        const auto& a = prerelease[i];
        const auto& b = other.prerelease[i];
        bool a_number = digits(a), b_number = digits(b);
        if (a_number && b_number) {
            if (auto order = a.size() <=> b.size(); order != 0) {
                return order;
            }
        } else if (a_number != b_number) {
            return a_number ? std::strong_ordering::less : std::strong_ordering::greater;
        }
        if (auto order = a.compare(b) <=> 0; order != 0) {
            return order;
        }
    }
    return prerelease.size() <=> other.prerelease.size();
}

Line Line::of(const Version& version) {
    return version.major ? Line{version.major, 0} : Line{0, version.minor};
}
std::string Line::text() const {
    return major ? std::to_string(major) : "0." + std::to_string(minor);
}
std::string Line::key() const {
    return major ? std::to_string(major) : "0-" + std::to_string(minor);
}

std::optional<Requirement> Requirement::parse(std::string_view text, std::string& error,
                                              std::string* suggestion, bool* machine_applicable) {
    auto suggest = [&](std::string_view bare, bool same) {
        std::string ignored;
        if (suggestion && Requirement::parse(bare, ignored)) {
            *suggestion = std::string(bare);
            if (machine_applicable) {
                *machine_applicable = same;
            }
        }
    };
    auto minimum_note = "a requirement is a minimum version such as \"1.4\"; it accepts every "
                        "later version with the same major version (or the same 0.minor)";
    if (text.starts_with("^") || text.starts_with(">=")) {
        auto bare = text.substr(text[0] == '^' ? 1 : 2);
        while (!bare.empty() && bare[0] == ' ') {
            bare.remove_prefix(1);
        }
        error = std::string("version operators are not used: ") + minimum_note;
        suggest(bare, true);
        return std::nullopt;
    }
    if (text.starts_with("~") || text.starts_with("=") || text.starts_with(">") ||
        text.starts_with("<") || text.ends_with(".*") || text == "*") {
        auto bare = text;
        while (!bare.empty() && std::string_view("~=<> ").find(bare[0]) != std::string_view::npos) {
            bare.remove_prefix(1);
        }
        if (bare.ends_with(".*")) {
            bare.remove_suffix(2);
        }
        error = std::string("version operators are not used: ") + minimum_note;
        suggest(bare, false);
        return std::nullopt;
    }
    Requirement requirement;
    auto body = text;
    if (body.find('+') != std::string_view::npos) {
        error = "build metadata ('+...') does not belong in a requirement";
        return std::nullopt;
    }
    auto dash = body.find('-');
    auto numbers = split(body.substr(0, dash), '.');
    if (numbers.empty() || numbers.size() > 3) {
        error = std::string("'") + std::string(text) +
                "' is not a version requirement: " + minimum_note;
        return std::nullopt;
    }
    uint64_t values[3] = {0, 0, 0};
    for (size_t i = 0; i < numbers.size(); ++i) {
        auto value = numeric(numbers[i]);
        if (!value) {
            error = std::string("'") + std::string(text) +
                    "' is not a version requirement: " + minimum_note;
            return std::nullopt;
        }
        values[i] = *value;
    }
    requirement.parts = static_cast<unsigned>(numbers.size());
    requirement.minimum.major = values[0];
    requirement.minimum.minor = values[1];
    requirement.minimum.patch = values[2];
    if (dash != std::string_view::npos) {
        if (numbers.size() != 3 ||
            !identifiers(body.substr(dash + 1), true, &requirement.minimum.prerelease)) {
            error = "a prerelease requirement is a full version such as \"1.4.0-rc.1\"";
            return std::nullopt;
        }
    }
    if (values[0] == 0 && numbers.size() == 1) {
        error = "a 0.x requirement needs its minor version, such as \"0.3\": below 1.0 each "
                "minor version is its own compatibility line";
        return std::nullopt;
    }
    return requirement;
}
bool Requirement::accepts(const Version& version) const {
    if (Line::of(version) != line() || version < minimum) {
        return false;
    }
    return version.prerelease.empty() || !minimum.prerelease.empty();
}
std::string Requirement::text() const {
    auto result = std::to_string(minimum.major);
    if (parts > 1) {
        result += "." + std::to_string(minimum.minor);
    }
    if (parts > 2) {
        result += "." + std::to_string(minimum.patch);
    }
    for (size_t i = 0; i < minimum.prerelease.size(); ++i) {
        result += (i ? "." : "-") + minimum.prerelease[i];
    }
    return result;
}
}
