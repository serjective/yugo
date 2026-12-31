#include "project_support.h"
#include "yugo/json.h"

using namespace yugo;
using namespace yugo::project_test;
namespace {
json::Value parsed(const std::string& text) {
    INFO(text);
    auto document = json::parse(text);
    REQUIRE(document.value);
    return *document.value;
}
std::string field(const json::Value& value, std::string_view key) {
    return std::string(value.string_field(key).value_or(""));
}
std::string error_code(const json::Value& answer) {
    INFO(answer.dump());
    REQUIRE(answer.find("error"));
    return field(*answer.find("error"), "code");
}
std::vector<std::string> paths(const json::Value& list) {
    std::vector<std::string> found;
    for (const auto& item : list.items()) {
        found.push_back(field(item, "path"));
    }
    return found;
}
struct Kasaba {
    TempDirectory directory;
    std::filesystem::path base = std::filesystem::weakly_canonical(directory.path());
    std::filesystem::path han = base / "han";
    std::filesystem::path konak = base / "konak.yugo";

    Kasaba() {
        write(han / "yugo.toml", manifest("han"));
        write(han / "src" / "main.yugo",
              "import avlija\n/// Rooms for the night.\nfunc sobe() -> Int { return "
              "avlija.kapija() + 7 }\nfunc main() -> Int { return sobe() }\n");
        write(han / "src" / "avlija" / "kapija.yugo",
              "/// The gate's width.\npublic func kapija() -> Int { return 60 }\n");
        write(han / "tests" / "nocenje.yugo",
              "import han\n@test func nocenje() { assert(1 == 1) }\n");
        write(base / "cesme" / "voda" / "izvor.yugo", "public func izvor() -> Int { return 67 }\n");
        write(konak, "import voda\nfunc main() -> Int { return voda.izvor() }\n");
    }
};
}

TEST_CASE("yugoc query answers for programs, modules and projects", "[query][driver]") {
    Kasaba k;
    auto program = yugoc(k.base, {"query", "describe", "konak.yugo:2:35", "-I", "cesme"}, 60);
    CHECK(program.exit_code == 0);
    CHECK(program.err.empty());
    auto described = parsed(program.out);
    CHECK(field(described, "kind") == "yugo.query");
    CHECK(field(*described.find("unit"), "kind") == "program");
    CHECK(field(*described.find("unit"), "root") == k.konak.string());
    CHECK(field(*described.find("unit"), "depth") == "types");
    CHECK(field(*described.find("result"), "path") == "voda.izvor");
    CHECK(field(*described.find("result")->find("location"), "file") ==
          (k.base / "cesme" / "voda" / "izvor.yugo").string());
    auto module = parsed(
        yugoc(k.base, {"query", "symbols", "--unit", "cesme/voda/izvor.yugo", "-Icesme"}, 60).out);
    CHECK(field(*module.find("unit"), "kind") == "module");
    CHECK(field(*module.find("unit"), "root") == "voda");
    CHECK(paths(*module.find("result")) == std::vector<std::string>{"voda.izvor"});

    auto project = parsed(yugoc(k.han, {"query", "symbols"}, 60).out);
    CHECK(field(*project.find("unit"), "kind") == "project");
    CHECK(field(*project.find("unit"), "root") == k.han.string());
    CHECK(project.find("unit")->integer_field("errors") == 0);
    CHECK(paths(*project.find("result")) ==
          std::vector<std::string>{"han.sobe", "han.main", "avlija.kapija"});
    auto uses = parsed(yugoc(k.han, {"query", "references", "avlija.kapija"}, 60).out);
    REQUIRE(uses.find("result"));
    REQUIRE(uses.find("result")->size() == 2);
    CHECK(field(uses.find("result")->items()[0], "in") == "han.sobe");
    CHECK(uses.find("result")->items()[1].bool_field("declaration") == true);
    auto anywhere = parsed(yugoc(k.base,
                                 {"query", "context",
                                  (k.han / "src" / "main.yugo").string() + ":3:35", "--depth=full"},
                                 60)
                               .out);
    CHECK(field(*anywhere.find("unit"), "kind") == "project");
    CHECK(field(*anywhere.find("unit"), "depth") == "full");
    CHECK(field(*anywhere.find("result"), "expectedType") == "Int");
    auto tests = parsed(yugoc(k.han, {"query", "symbols", "--tests"}, 60).out);
    CHECK(paths(*tests.find("result")) == std::vector<std::string>{"tests.nocenje"});
    auto interface = parsed(yugoc(k.han, {"query", "interface", "avlija"}, 60).out);
    CHECK(field(interface.find("result")->find("declarations")->items()[0], "documentation") ==
          "The gate's width.");
    auto raw = parsed(
        yugoc(k.han, {"query", "--request", R"({"query":"describe","symbol":"sobe","id":67})"}, 60)
            .out);
    CHECK(raw.integer_field("id") == 67);
    CHECK(field(*raw.find("result"), "documentation") == "Rooms for the night.");
}

TEST_CASE("yugoc query reports failures as JSON with exit status 1", "[query][driver]") {
    Kasaba k;
    auto missing = yugoc(k.han, {"query", "describe", "han.odaja"}, 60);
    CHECK(missing.exit_code == 1);
    CHECK(error_code(parsed(missing.out)) == "Q0003");
    auto usage = yugoc(k.han, {"query", "describe", "sobe", "--bajram"}, 60);
    CHECK(usage.exit_code == 1);
    CHECK(error_code(parsed(usage.out)) == "Q0001");
    CHECK(error_code(parsed(yugoc(k.han, {"query"}, 60).out)) == "Q0001");
    CHECK(error_code(parsed(yugoc(k.han, {"query", "sevdah"}, 60).out)) == "Q0002");
    auto nowhere = yugoc(k.base, {"query", "symbols"}, 60);
    CHECK(nowhere.exit_code == 1);
    CHECK(error_code(parsed(nowhere.out)) == "Q0006");
    CHECK(error_code(parsed(yugoc(k.base, {"query", "symbols", "--unit", "nema.yugo"}, 60).out)) ==
          "Q0006");
    write(k.han / "yugo.toml", "[package\n");
    CHECK(error_code(parsed(yugoc(k.han, {"query", "symbols"}, 60).out)) == "Q0006");
    write(k.konak, "import voda\nfunc main() -> Int { return voda.izvor() + nema }\n");
    auto broken =
        yugoc(k.base, {"query", "diagnostics", "--unit", "konak.yugo", "-I", "cesme"}, 60);
    CHECK(broken.exit_code == 0);
    auto reported = parsed(broken.out);
    CHECK(reported.find("unit")->integer_field("errors") == 1);
    REQUIRE(reported.find("result")->size() == 1);
    CHECK(field(reported.find("result")->items()[0], "severity") == "error");
    auto help = yugoc(k.base, {"query", "--help"}, 60);
    CHECK(help.exit_code == 0);
    CHECK(help.out.find("yugoc query --serve") != std::string::npos);
}

TEST_CASE("yugoc query --serve answers a line at a time and sees edits", "[query][driver]") {
    Kasaba k;
    ProcessSession sofra;
    REQUIRE(sofra.start({YUGO_TEST_COMPILER, "query", "--serve", "--unit", k.han.string()}));
    size_t answered = 0;
    auto ask = [&](const std::string& request) {
        REQUIRE(sofra.write(request + "\n"));
        auto lines = [&](std::string_view out) {
            return static_cast<size_t>(std::count(out.begin(), out.end(), '\n'));
        };
        REQUIRE(
            sofra.read_until([&](std::string_view out) { return lines(out) > answered; }, 60000));
        std::string_view out = sofra.out();
        size_t begin = 0;
        for (size_t i = 0; i < answered; ++i) {
            begin = out.find('\n', begin) + 1;
        }
        ++answered;
        return parsed(std::string(out.substr(begin, out.find('\n', begin) - begin)));
    };
    auto first = ask(R"({"id":1,"query":"describe","symbol":"han.sobe"})");
    CHECK(first.integer_field("id") == 1);
    CHECK(field(*first.find("result"), "signature") == "func sobe() -> Int");
    write(k.han / "src" / "main.yugo",
          "import avlija\nfunc sobe(kat: Int) -> Int { return avlija.kapija() + kat }\n"
          "func cardak() -> Int { return 67 }\nfunc main() -> Int { return sobe(kat: 7) }\n");
    auto second = ask(R"({"id":"iki","query":"describe","symbol":"han.sobe"})");
    CHECK(field(second, "id") == "iki");
    CHECK(field(*second.find("result"), "signature") == "func sobe(kat: Int) -> Int");
    CHECK(paths(*ask(R"({"query":"symbols","text":"cardak"})").find("result")) ==
          std::vector<std::string>{"han.cardak"});
    auto other = ask(R"({"query":"symbols","unit":")" + k.konak.string() + "\"}");
    CHECK(field(*other.find("unit"), "kind") == "program");
    CHECK(other.find("unit")->integer_field("errors") == 1);
    CHECK(error_code(ask("selam")) == "Q0001");
    CHECK(error_code(ask("[67]")) == "Q0001");
    CHECK(error_code(ask(R"({"query":"symbols","text":")" + std::string((1 << 20) + 67, 'a') +
                         "\"}")) == "Q0007");
    CHECK(ask(R"({"id":4,"query":"definition","symbol":"kapija"})").integer_field("id") == 4);
    write(k.han / "yugo.toml", manifest("han", "[sources]\nlayout = \"recursive\"\n"
                                               "modules = [\"avlija\"]\n"));
    auto turbe = k.han / "src" / "hanlar" / "kapi" / "turbe.yugo";
    write(turbe, "func turbe() -> Int { return 67 }\n");
    auto turbe_paths = [&] {
        return paths(*ask(R"({"query":"symbols","text":"turbe"})").find("result"));
    };
    CHECK(turbe_paths() == std::vector<std::string>{"han.turbe"});
    auto moved = turbe.parent_path() / "ic" / "edirne.yugo";
    write(moved, "func turbe_ici() -> Int { return 67 }\n");
    CHECK(turbe_paths().size() == 2);
    std::filesystem::remove(moved);
    CHECK(turbe_paths() == std::vector<std::string>{"han.turbe"});
    auto finished = sofra.wait(30000);
    CHECK(finished.exit_code == 0);
    CHECK_FALSE(finished.timed_out);
}
