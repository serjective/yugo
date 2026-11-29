#ifndef YUGO_TESTS_LSP_SUPPORT_H
#define YUGO_TESTS_LSP_SUPPORT_H
#include "yugo/driver.h"
#include "yugo/json.h"
#include "yugo/lsp.h"
#include "yugo/rpc.h"
#include <catch2/catch_test_macros.hpp>
#include <mutex>

namespace lsp_test {
using namespace yugo;

inline lsp::ServerOptions options(std::vector<std::filesystem::path> roots = {},
                                  bool threaded = false) {
    lsp::ServerOptions result;
    result.module_paths = std::move(roots);
    result.threaded = threaded;
    result.modules.load = [](std::string_view name,
                             const std::vector<std::filesystem::path>& search) {
        return discover_module(name, search, "");
    };
    result.modules.module_of_file = [](const std::filesystem::path& file,
                                       const std::vector<std::filesystem::path>& search) {
        return module_of_file(file, search, "");
    };
    return result;
}
inline std::string uri(const std::filesystem::path& path) {
    std::error_code ec;
    auto canonical = std::filesystem::weakly_canonical(path, ec);
    return "file://" + (ec ? path : canonical).string();
}
struct Marked {
    std::string text;
    std::vector<uint32_t> offsets;
};
inline Marked marked(std::string_view source) {
    Marked result;
    for (char c : source) {
        if (c == '$') {
            result.offsets.push_back(static_cast<uint32_t>(result.text.size()));
        } else {
            result.text += c;
        }
    }
    return result;
}
inline json::Value object(std::initializer_list<std::pair<std::string, json::Value>> members) {
    auto result = json::Value::object();
    for (const auto& [key, value] : members) {
        result.set(key, value);
    }
    return result;
}
inline json::Value array(std::initializer_list<json::Value> items) {
    auto result = json::Value::array();
    for (const auto& item : items) {
        result.push(item);
    }
    return result;
}

class Client {
  public:
    explicit Client(lsp::ServerOptions server_options = options())
        : threaded_(server_options.threaded),
          server_(std::make_unique<lsp::Server>(
              [this](const std::string& bytes) {
                  std::lock_guard lock(mutex_);
                  framer_.append(bytes);
                  std::string body;
                  // Possibly the worker thread: record problems, assert later.
                  while (framer_.next(body) == rpc::FrameStatus::Frame) {
                      auto parsed = json::parse(body, {size_t{64} << 20, 64});
                      if (parsed.value) {
                          messages_.push_back(std::move(*parsed.value));
                      } else {
                          ++malformed_;
                      }
                  }
              },
              std::move(server_options))) {}
    lsp::Server& server() {
        return *server_;
    }
    size_t malformed() {
        std::lock_guard lock(mutex_);
        return malformed_ + (framer_.buffered() ? 1 : 0);
    }
    bool raw(std::string_view bytes) {
        return server_->receive(bytes);
    }
    bool send(const json::Value& message) {
        return raw(rpc::frame(message.dump()));
    }
    int64_t send_request(std::string method, json::Value params) {
        auto id = next_id_++;
        send(object({{"jsonrpc", "2.0"}, {"id", id}, {"method", method}, {"params", params}}));
        return id;
    }
    void notify(std::string method, json::Value params) {
        send(object({{"jsonrpc", "2.0"}, {"method", method}, {"params", params}}));
        settle();
    }
    void settle() {
        if (threaded_) {
            server_->wait_idle();
        }
    }
    json::Value request(std::string method, json::Value params, bool* error = nullptr) {
        auto id = send_request(std::move(method), std::move(params));
        settle();
        auto message = take_response(id);
        REQUIRE(message);
        if (error) {
            *error = message->find("error") != nullptr;
        }
        const auto* result = message->find("result");
        if (!result) {
            result = message->find("error");
        }
        REQUIRE(result);
        return *result;
    }
    std::optional<json::Value> take_response(int64_t id) {
        std::lock_guard lock(mutex_);
        for (auto it = messages_.begin(); it != messages_.end(); ++it) {
            if (it->integer_field("id") == id && !it->find("method")) {
                auto message = std::move(*it);
                messages_.erase(it);
                return message;
            }
        }
        return std::nullopt;
    }
    std::vector<json::Value> take(std::string_view method) {
        std::lock_guard lock(mutex_);
        std::vector<json::Value> result;
        for (auto it = messages_.begin(); it != messages_.end();) {
            if (it->string_field("method") == method) {
                result.push_back(std::move(*it));
                it = messages_.erase(it);
            } else {
                ++it;
            }
        }
        return result;
    }
    std::vector<json::Value> all() {
        std::lock_guard lock(mutex_);
        return std::exchange(messages_, {});
    }
    json::Value initialize(json::Value options = json::Value::object(),
                           std::vector<std::string> encodings = {"utf-16"}, std::string root = {}) {
        auto offered = json::Value::array();
        for (const auto& encoding : encodings) {
            offered.push(encoding);
        }
        auto params = object(
            {{"processId", nullptr},
             {"capabilities", object({{"general", object({{"positionEncodings", offered}})}})},
             {"initializationOptions", std::move(options)}});
        if (!root.empty()) {
            params.set("rootUri", uri(root));
        }
        auto result = request("initialize", std::move(params));
        notify("initialized", json::Value::object());
        return result;
    }
    void open(const std::string& document, std::string text, int64_t version = 1) {
        notify("textDocument/didOpen",
               object({{"textDocument", object({{"uri", document},
                                                {"languageId", "yugo"},
                                                {"version", version},
                                                {"text", std::move(text)}})}}));
    }
    void change(const std::string& document, std::string text, int64_t version) {
        notify("textDocument/didChange",
               object({{"textDocument", object({{"uri", document}, {"version", version}})},
                       {"contentChanges", array({object({{"text", std::move(text)}})})}}));
    }
    void close(const std::string& document) {
        notify("textDocument/didClose", object({{"textDocument", object({{"uri", document}})}}));
    }
    std::optional<json::Value> diagnostics(const std::string& document) {
        std::optional<json::Value> result;
        for (auto& message : take("textDocument/publishDiagnostics")) {
            const auto* params = message.find("params");
            if (params->string_field("uri") == document) {
                result = *params;
            } else {
                std::lock_guard lock(mutex_);
                messages_.push_back(std::move(message));
            }
        }
        return result;
    }
    json::Value text_document(const std::string& document) {
        return object({{"textDocument", object({{"uri", document}})}});
    }

  private:
    bool threaded_;
    std::mutex mutex_;
    rpc::Framer framer_{{4096, size_t{64} << 20}};
    std::vector<json::Value> messages_;
    size_t malformed_ = 0;
    int64_t next_id_ = 1;
    std::unique_ptr<lsp::Server> server_;
};
inline std::vector<std::string> codes(const json::Value& published) {
    std::vector<std::string> result;
    for (const auto& diagnostic : published.find("diagnostics")->items()) {
        result.emplace_back(diagnostic.string_field("code").value_or(""));
    }
    return result;
}
inline std::vector<std::string> error_codes(const json::Value& published) {
    std::vector<std::string> result;
    for (const auto& diagnostic : published.find("diagnostics")->items()) {
        if (diagnostic.integer_field("severity") == 1) {
            result.emplace_back(diagnostic.string_field("code").value_or(""));
        }
    }
    return result;
}
inline yugo::LineCharacter start_of(const json::Value& diagnostic) {
    const auto* start = diagnostic.find("range")->find("start");
    return {static_cast<uint32_t>(*start->integer_field("line")),
            static_cast<uint32_t>(*start->integer_field("character"))};
}
}
template <> struct Catch::StringMaker<yugo::LineCharacter> {
    static std::string convert(const yugo::LineCharacter& position) {
        return "{" + std::to_string(position.line) + ", " + std::to_string(position.character) +
               "}";
    }
};
#endif
