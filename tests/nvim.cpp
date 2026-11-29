#include "yugo/support.h"
#include "yugo/syntax.h"
#include "yugo/token.h"
#include <catch2/catch_test_macros.hpp>
#include <regex>

using namespace yugo;
namespace {
std::filesystem::path source_root() {
    return std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
}
std::string text_of(const std::filesystem::path& path) {
    std::string error;
    auto text = read_file(path, error);
    INFO(error);
    REQUIRE(text);
    return *text;
}
bool contains_word(std::string_view text, std::string_view word) {
    auto identifier = [](char c) {
        return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') ||
               c == '_';
    };
    for (size_t at = text.find(word); at != std::string_view::npos; at = text.find(word, at + 1)) {
        bool before = at == 0 || !identifier(text[at - 1]);
        bool after = at + word.size() >= text.size() || !identifier(text[at + word.size()]);
        if (before && after) {
            return true;
        }
    }
    return false;
}
}

TEST_CASE("the Vim syntax and TextMate grammar cover every keyword", "[nvim][syntax]") {
    auto vim = text_of(source_root() / "editors/nvim/syntax/yugo.vim");
    auto grammar = text_of(source_root() / "editors/vscode/syntaxes/yugo.tmLanguage.json");
    auto words = reserved_words();
    auto contextual = contextual_words();
    words.insert(words.end(), contextual.begin(), contextual.end());
    REQUIRE(words.size() > 60);
    for (auto word : words) {
        if (word == "_") {
            continue;
        }
        INFO(word);
        CHECK(contains_word(vim, word));
        if (word.front() >= 'a' && word.front() <= 'z') {
            CHECK(contains_word(grammar, word));
        }
    }
    auto parser = text_of(source_root() / "src/parser/parser.cpp");
    std::regex call(R"re(word\("([^"]+)"\))re");
    size_t calls = 0;
    for (std::sregex_iterator it(parser.begin(), parser.end(), call), end; it != end; ++it) {
        auto spelling = (*it)[1].str();
        INFO(spelling);
        CHECK(std::find(contextual.begin(), contextual.end(), spelling) != contextual.end());
        ++calls;
    }
    CHECK(calls > 20);
}

#ifdef YUGO_TEST_NVIM
namespace {
std::optional<int> neovim_minor() {
    auto version = run_process({YUGO_TEST_NVIM, "--version"}, 30);
    std::smatch match;
    std::regex pattern(R"(NVIM v(\d+)\.(\d+))");
    if (!version.ok() || !std::regex_search(version.out, match, pattern)) {
        return std::nullopt;
    }
    return std::stoi(match[1]) > 0 ? 99 : std::stoi(match[2]);
}
EnvironmentOverrides isolated(const std::filesystem::path& root) {
    EnvironmentOverrides result;
    for (auto name : {"XDG_CONFIG_HOME", "XDG_DATA_HOME", "XDG_STATE_HOME", "XDG_CACHE_HOME"}) {
        auto directory = root / name;
        std::filesystem::create_directories(directory);
        result.emplace_back(name, directory.string());
    }
    return result;
}
}
TEST_CASE("the Neovim plugin drives yugo-lsp and yugoc headlessly", "[nvim]") {
    auto minor = neovim_minor();
    if (!minor || *minor < 11) {
        SKIP("Neovim 0.11 or newer is required");
    }
    TempDirectory directory;
    auto environment = isolated(directory.path());
    auto work = directory.path() / "work";
    std::filesystem::create_directories(work);
    auto plugin = source_root() / "editors/nvim";
    auto result = run_process({YUGO_TEST_NVIM, "--headless", "--clean", "-u",
                               (plugin / "tests/minimal_init.lua").string(), "-l",
                               (plugin / "tests/smoke.lua").string(), YUGO_TEST_LSP,
                               YUGO_TEST_COMPILER, YUGO_TEST_DEBUGGER, work.string()},
                              180, 1 << 20, environment);
    INFO(result.out + result.err + result.error);
    CHECK_FALSE(result.timed_out);
    CHECK(result.exit_code == 0);
    CHECK(result.out.find("YUGO-NVIM-OK") != std::string::npos);
}
TEST_CASE("the Neovim help file has valid tags", "[nvim]") {
    auto minor = neovim_minor();
    if (!minor || *minor < 11) {
        SKIP("Neovim 0.11 or newer is required");
    }
    TempDirectory directory;
    auto environment = isolated(directory.path());
    auto doc = directory.path() / "doc";
    std::filesystem::create_directories(doc);
    std::filesystem::copy_file(source_root() / "editors/nvim/doc/yugo.txt", doc / "yugo.txt");
    auto result =
        run_process({YUGO_TEST_NVIM, "--headless", "--clean", "-c",
                     "try | helptags " + doc.string() + " | catch | cquit 1 | endtry", "-c", "qa!"},
                    60, 1 << 20, environment);
    INFO(result.out + result.err);
    CHECK(result.exit_code == 0);
    auto tags = text_of(doc / "tags");
    for (auto tag :
         {"yugo.txt", "yugo-configuration", ":YugoCheck", ":YugoMir", ":YugoTest", "yugo-codelens",
          "yugo-dap", ":YugoBuild", ":YugoFetch", ":YugoUpdate", "yugo-projects"}) {
        INFO(tag);
        CHECK(tags.find(std::string(tag) + "\t") != std::string::npos);
    }
}
#endif
