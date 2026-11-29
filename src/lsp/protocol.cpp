#include "internal.h"

namespace yugo::lsp {
namespace {
bool unreserved(unsigned char c) {
    return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '-' ||
           c == '.' || c == '_' || c == '~' || c == '/';
}
int hex_value(char c) {
    if (c >= '0' && c <= '9') {
        return c - '0';
    }
    if (c >= 'a' && c <= 'f') {
        return c - 'a' + 10;
    }
    if (c >= 'A' && c <= 'F') {
        return c - 'A' + 10;
    }
    return -1;
}
}

std::string uri_from_path(const std::filesystem::path& path) {
    static constexpr char hex[] = "0123456789ABCDEF";
    std::string result = "file://";
    for (unsigned char c : path.string()) {
        if (unreserved(c)) {
            result += static_cast<char>(c);
        } else {
            result += '%';
            result += hex[c >> 4];
            result += hex[c & 15];
        }
    }
    return result;
}
std::optional<std::filesystem::path> path_from_uri(std::string_view uri) {
    constexpr std::string_view scheme = "file://";
    if (!uri.starts_with(scheme)) {
        return std::nullopt;
    }
    uri.remove_prefix(scheme.size());
    if (uri.starts_with("localhost/")) {
        uri.remove_prefix(9);
    }
    if (!uri.starts_with('/')) {
        return std::nullopt;
    }
    std::string decoded;
    for (size_t i = 0; i < uri.size(); ++i) {
        if (uri[i] == '%') {
            if (i + 2 >= uri.size()) {
                return std::nullopt;
            }
            int high = hex_value(uri[i + 1]), low = hex_value(uri[i + 2]);
            if (high < 0 || low < 0) {
                return std::nullopt;
            }
            decoded += static_cast<char>(high * 16 + low);
            i += 2;
        } else if (uri[i] == '?' || uri[i] == '#') {
            break;
        } else {
            decoded += uri[i];
        }
    }
    if (decoded.find('\0') != std::string::npos) {
        return std::nullopt;
    }
    return std::filesystem::path(decoded);
}
json::Value position_json(LineCharacter position) {
    auto result = json::Value::object();
    result.set("line", position.line);
    result.set("character", position.character);
    return result;
}
std::optional<LineCharacter> position_from_json(const json::Value* value) {
    if (!value) {
        return std::nullopt;
    }
    auto line = value->integer_field("line"), character = value->integer_field("character");
    if (!line || !character || *line < 0 || *character < 0 || *line > UINT32_MAX ||
        *character > UINT32_MAX) {
        return std::nullopt;
    }
    return LineCharacter{static_cast<uint32_t>(*line), static_cast<uint32_t>(*character)};
}
json::Value range_json(const Sources& sources, SourceSpan span, PositionEncoding encoding) {
    auto result = json::Value::object();
    if (!span.file) {
        result.set("start", position_json({}));
        result.set("end", position_json({}));
        return result;
    }
    result.set("start", position_json(sources.line_character(span.file, span.begin, encoding)));
    result.set("end", position_json(sources.line_character(span.file, span.end, encoding)));
    return result;
}
std::string_view encoding_name(PositionEncoding encoding) {
    switch (encoding) {
    case PositionEncoding::Utf8:
        return "utf-8";
    case PositionEncoding::Utf16:
        return "utf-16";
    case PositionEncoding::Utf32:
        return "utf-32";
    }
    return "utf-16";
}
json::Value response(const json::Value& id, json::Value result) {
    auto message = json::Value::object();
    message.set("jsonrpc", "2.0");
    message.set("id", id);
    message.set("result", std::move(result));
    return message;
}
json::Value error_response(const json::Value& id, int code, std::string text) {
    auto error = json::Value::object();
    error.set("code", code);
    error.set("message", std::move(text));
    auto message = json::Value::object();
    message.set("jsonrpc", "2.0");
    message.set("id", id);
    message.set("error", std::move(error));
    return message;
}
json::Value notification(std::string method, json::Value params) {
    auto message = json::Value::object();
    message.set("jsonrpc", "2.0");
    message.set("method", std::move(method));
    message.set("params", std::move(params));
    return message;
}
}
