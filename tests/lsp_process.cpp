#include "lsp_support.h"
#include "yugo/support.h"

using namespace yugo;
using namespace lsp_test;

#ifdef YUGO_TEST_LSP
namespace {
bool frames(std::string_view out, std::vector<json::Value>& messages) {
    rpc::Framer framer({4096, size_t{64} << 20});
    framer.append(out);
    messages.clear();
    std::string body;
    rpc::FrameStatus status;
    while ((status = framer.next(body)) == rpc::FrameStatus::Frame) {
        auto parsed = json::parse(body, {size_t{64} << 20, 64});
        if (!parsed.value) {
            return false;
        }
        messages.push_back(std::move(*parsed.value));
    }
    return status == rpc::FrameStatus::NeedMore;
}
std::string message(const json::Value& value) {
    return rpc::frame(value.dump());
}
}
TEST_CASE("yugo-lsp speaks framed JSON-RPC while the client keeps stdin open", "[lsp][process]") {
    TempDirectory directory;
    auto document = uri(directory.path() / "nis.yugo");
    ProcessSession server;
    REQUIRE(
        server.start({YUGO_TEST_LSP, "--stdio", "--log", (directory.path() / "nis.log").string()}));
    REQUIRE(server.write(message(object(
        {{"jsonrpc", "2.0"},
         {"id", 1},
         {"method", "initialize"},
         {"params", object({{"processId", nullptr}, {"capabilities", json::Value::object()}})}}))));
    std::vector<json::Value> messages;
    auto has = [&](auto predicate) {
        return [&, predicate](std::string_view out) {
            return frames(out, messages) &&
                   std::any_of(messages.begin(), messages.end(), predicate);
        };
    };
    INFO(server.out() + server.err());
    REQUIRE(server.read_until(has([](const json::Value& m) { return m.integer_field("id") == 1; }),
                              20000));
    REQUIRE(server.write(
        message(object(
            {{"jsonrpc", "2.0"}, {"method", "initialized"}, {"params", json::Value::object()}})) +
        message(object(
            {{"jsonrpc", "2.0"},
             {"method", "textDocument/didOpen"},
             {"params", object({{"textDocument",
                                 object({{"uri", document},
                                         {"languageId", "yugo"},
                                         {"version", 67},
                                         {"text", "func main() { let x: Int = true }"}})}})}}))));
    REQUIRE(server.read_until(has([](const json::Value& m) {
                                  return m.string_field("method") ==
                                         "textDocument/publishDiagnostics";
                              }),
                              20000));
    const json::Value* published = nullptr;
    for (const auto& item : messages) {
        if (item.string_field("method") == "textDocument/publishDiagnostics") {
            published = item.find("params");
        }
    }
    REQUIRE(published);
    CHECK(published->integer_field("version") == 67);
    CHECK(codes(*published) == std::vector<std::string>{"E0203"});
    REQUIRE(server.write(message(object({{"jsonrpc", "2.0"}, {"id", 2}, {"method", "shutdown"}})) +
                         message(object({{"jsonrpc", "2.0"}, {"method", "exit"}}))));
    auto finished = server.wait(20000);
    CHECK(finished.exit_code == 0);
    CHECK(frames(finished.out, messages));
    std::string error;
    auto log = read_file(directory.path() / "nis.log", error);
    REQUIRE(log);
    CHECK(log->find("analyzed") != std::string::npos);
}
TEST_CASE("the language server worker analyzes a package test file", "[lsp][process]") {
    TempDirectory directory;
    auto calisir = directory.path() / "src/main.test.yugo";
    std::filesystem::create_directories(calisir.parent_path());
    std::string error;
    const std::string text = "@test func calisir() { assert(60 + 7 == 67) }\n";
    REQUIRE(write_file(directory.path() / "yugo.toml",
                       "[package]\nname = \"edirne\"\nversion = \"0.1.0\"\n", error));
    REQUIRE(write_file(calisir, text, error));
    REQUIRE(write_file(calisir.parent_path() / "main.yugo", "func main() {}\n", error));
    auto document = uri(calisir);
    ProcessSession server;
    REQUIRE(server.start({YUGO_TEST_LSP}));
    REQUIRE(server.write(
        message(object({{"jsonrpc", "2.0"},
                        {"id", 1},
                        {"method", "initialize"},
                        {"params", object({{"rootUri", uri(directory.path())}})}})) +
        message(object({{"jsonrpc", "2.0"}, {"method", "initialized"}})) +
        message(object({{"jsonrpc", "2.0"},
                        {"method", "textDocument/didOpen"},
                        {"params", object({{"textDocument", object({{"uri", document},
                                                                    {"languageId", "yugo"},
                                                                    {"version", 67},
                                                                    {"text", text}})}})}})) +
        message(object({{"jsonrpc", "2.0"},
                        {"id", 2},
                        {"method", "textDocument/codeLens"},
                        {"params", object({{"textDocument", object({{"uri", document}})}})}}))));

    std::vector<json::Value> messages;
    const json::Value* reply = nullptr;
    auto answered = server.read_until(
        [&](std::string_view out) {
            if (frames(out, messages)) {
                for (const auto& item : messages) {
                    if (item.integer_field("id") == 2) {
                        reply = &item;
                        return true;
                    }
                }
            }
            return false;
        },
        20000);
    INFO(server.err());
    REQUIRE(answered);
    INFO(reply->dump());
    const auto* lenses = reply->find("result");
    REQUIRE(lenses);
    REQUIRE(lenses->is_array());
    REQUIRE(lenses->size() == 1);
    const auto& lens = lenses->items()[0];
    REQUIRE(lens.find("command"));
    const auto* arguments = lens.find("command")->find("arguments");
    REQUIRE(arguments);
    REQUIRE(arguments->size() == 1);
    CHECK(arguments->items()[0].string_field("name") == "edirne.calisir");
    CHECK(arguments->items()[0].string_field("unit") == "project");
    REQUIRE(server.write(message(object({{"jsonrpc", "2.0"}, {"id", 3}, {"method", "shutdown"}})) +
                         message(object({{"jsonrpc", "2.0"}, {"method", "exit"}}))));
    CHECK(server.wait(20000).exit_code == 0);
}
TEST_CASE("yugo-lsp reports failure at end of input and rejects bad arguments", "[lsp][process]") {
    auto initialize = message(object({{"jsonrpc", "2.0"},
                                      {"id", 1},
                                      {"method", "initialize"},
                                      {"params", json::Value::object()}}));
    auto ended = run_process({YUGO_TEST_LSP}, 30, 1 << 20, {}, std::string_view(initialize));
    CHECK(ended.exit_code == 1);
    std::vector<json::Value> messages;
    CHECK(frames(ended.out, messages));
    REQUIRE(messages.size() == 1);
    CHECK(messages[0].find("result") != nullptr);
    auto bad = run_process({YUGO_TEST_LSP, "--novi-sad"}, 30);
    CHECK(bad.exit_code == 2);
    CHECK(bad.err.find("unknown argument") != std::string::npos);
    auto version = run_process({YUGO_TEST_LSP, "--version"}, 30);
    CHECK(version.ok());
    CHECK(version.out.starts_with("yugo-lsp "));
}
#endif
