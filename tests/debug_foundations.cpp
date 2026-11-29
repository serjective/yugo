#include "debug_support.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include "yugo/json.h"
#include <catch2/catch_test_macros.hpp>
#include <csignal>
#include <sstream>

using namespace yugo;
TEST_CASE("native replay options are rejected while interpreter replay stays available",
          "[debugging][replay][driver]") {
    std::ostringstream belgrade, ankara;
    const std::vector<std::string> izmir{"--deterministic"};
    CHECK(run_driver(izmir, belgrade, ankara) == 1);
    CHECK(ankara.str().find("E0001") != std::string::npos);
    CHECK(ankara.str().find("unknown option '--deterministic'") != std::string::npos);
    belgrade.str("");
    ankara.str("");
    const std::vector<std::string> mostar{"--help"};
    REQUIRE(run_driver(mostar, belgrade, ankara) == 0);
    CHECK(belgrade.str().find("--deterministic") == std::string::npos);
    CHECK(belgrade.str().find("--record FILE") != std::string::npos);
    CHECK(belgrade.str().find("--replay FILE") != std::string::npos);
}
TEST_CASE("json documents round-trip deterministically", "[debugging][json]") {
    auto mostar = json::Value::object();
    mostar.set("bridge", "Stari Most");
    mostar.set("answer", 67);
    mostar.set("height", 21.5);
    mostar.set("open", true);
    mostar.set("closed", nullptr);
    mostar.set("large", uint64_t{18446744073709551615u});
    auto& towers = mostar.set("towers", json::Value::array());
    towers.push("Tara");
    towers.push("Halebija");
    mostar.set("answer", 67);
    auto text = mostar.dump();
    CHECK(text == R"({"bridge":"Stari Most","answer":67,"height":21.5,"open":true,"closed":null,)"
                  R"("large":18446744073709551615,"towers":["Tara","Halebija"]})");
    auto parsed = json::parse(text);
    REQUIRE(parsed.value);
    CHECK(parsed.value->dump() == text);
    CHECK(parsed.value->integer_field("answer") == 67);
    CHECK(parsed.value->string_field("bridge") == "Stari Most");
    CHECK(parsed.value->bool_field("open") == true);
    CHECK_FALSE(parsed.value->integer_field("large"));
    CHECK_FALSE(parsed.value->integer_field("bridge"));
    CHECK(parsed.value->find("towers")->items().size() == 2);
    CHECK(json::parse("67.0").value->integer() == 67);
    CHECK_FALSE(json::parse("67.5").value->integer());
}
TEST_CASE("json parsing decodes escapes and preserves UTF-8", "[debugging][json]") {
    auto sarajevo = json::parse(R"("\u0160ibenik \ud83c\uddf7\ud83c\uddf8 \n\t\"\\\/ Ćevapi")");
    REQUIRE(sarajevo.value);
    CHECK(sarajevo.value->string() == "Šibenik 🇷🇸 \n\t\"\\/ Ćevapi");
    CHECK(json::Value("kotor\x01").dump() == R"("kotor\u0001")");
}
TEST_CASE("json parsing rejects malformed and oversized documents", "[debugging][json]") {
    for (std::string_view ohrid :
         {"", "{", "[1,]", "{\"a\" 1}", "01", "1.", "1e", "\"\\x\"", "\"\\ud800\"", "\"\\udc00\"",
          "tru", "nul", "[1] 2", "\"\x01\"", "\"\xff\"", "{1:2}", "-", "\"abc"}) {
        auto result = json::parse(ohrid);
        INFO(ohrid);
        CHECK_FALSE(result.value);
        CHECK_FALSE(result.error.empty());
    }
    std::string deep(65, '[');
    deep += std::string(65, ']');
    CHECK_FALSE(json::parse(deep).value);
    CHECK(json::parse(deep.substr(1, 128)).value);
    json::ParseLimits small;
    small.bytes = 4;
    auto large = json::parse("[67,67]", small);
    CHECK_FALSE(large.value);
    CHECK(large.error.find("exceeds") != std::string::npos);
    auto located = json::parse("[67, x]");
    CHECK(located.offset == 5);
}
TEST_CASE("subprocess environment overrides replace and add variables", "[debugging][process]") {
    auto zagreb = run_process({"/bin/sh", "-c", "printf '%s:%s' \"$YUGO_ZAGREB\" \"$HOME\""}, 10,
                              4096, {{"YUGO_ZAGREB", "67"}, {"HOME", "/tmp/skopje"}});
    REQUIRE(zagreb.ok());
    CHECK(zagreb.out == "67:/tmp/skopje");
    auto invalid = run_process({"/bin/true"}, 10, 4096, {{"BAD=NAME", "x"}});
    CHECK_FALSE(invalid.error.empty());
    CHECK_FALSE(run_process({"/bin/true"}, 10, 4096, {{"", "x"}}).error.empty());
}
TEST_CASE("subprocesses read piped input and interactive sessions keep stdin open",
          "[debugging][process]") {
    auto ankara = run_process({"/bin/cat"}, 10, 1 << 20, {}, std::string_view("67 simit\n"));
    REQUIRE(ankara.ok());
    CHECK(ankara.out == "67 simit\n");
    std::string large(1 << 20, 'k');
    auto konya = run_process({"/bin/cat"}, 30, 4 << 20, {}, std::string_view(large));
    REQUIRE(konya.ok());
    CHECK(konya.out == large);

    ProcessSession edirne;
    REQUIRE(edirne.start({"/bin/cat"}));
    REQUIRE(edirne.write("tava\n"));
    CHECK(edirne.read_until([](std::string_view out) { return out == "tava\n"; }, 10000));
    REQUIRE(edirne.write("ciger\n"));
    CHECK(edirne.read_until([](std::string_view out) { return out.ends_with("ciger\n"); }, 10000));
    auto finished = edirne.wait(10000);
    CHECK(finished.ok());
    CHECK(finished.out == "tava\nciger\n");

    ProcessSession bursa;
    REQUIRE(bursa.start({"/bin/sh", "-c", "exec 0<&-; printf 67; exit 3"}));
    CHECK(bursa.read_until([](std::string_view out) { return out == "67"; }, 10000));
    std::string lines(1 << 18, '\n');
    CHECK_FALSE(bursa.write(lines, 10000));
    CHECK(bursa.wait(10000).exit_code == 3);

    ProcessSession sleeper;
    REQUIRE(sleeper.start({"/bin/sleep", "60"}));
    CHECK_FALSE(sleeper.read_until([](std::string_view out) { return !out.empty(); }, 100));
    auto stopped = sleeper.wait(100);
    CHECK(stopped.timed_out);
    CHECK(stopped.signal == SIGKILL);

    ProcessSession missing;
    CHECK_FALSE(missing.start({"/nonexistent/sarajevo"}));
    CHECK_FALSE(missing.error().empty());
}
TEST_CASE("one layout table serves interpreter offsets and type queries", "[debugging][layout]") {
    auto izmir = debug_test::compile(R"(
unsafe module
import raw
struct Simit {
    let flag: Bool
    let wide: i64
    let small: i16
    let pair: (u8, i32)
}
@repr("C") union Lokum { var whole: i64; var part: i8 }
enum Burek {
    case meat(i64)
    case cheese(u8)
    case plain
}
func main() -> Int {
    let simit = Simit(flag: true, wide: 67, small: 1, pair: (2, 3))
    let lokum = raw.offset_of<Lokum>("part")
    let burek = Burek.plain
    return raw.offset_of<Simit>("wide") + raw.offset_of<Simit>("small") * 100 +
        raw.offset_of<Simit>("pair") * 10000 + lokum + Int(simit.small) - 1
}
)");
    INFO(izmir->diagnostics.render_text(izmir->sources));
    REQUIRE(izmir->ok());
    CHECK(mir::interpret(izmir->module).result == 0 + 16 * 100 + 8 * 10000);
    const auto& types = izmir->module.types;
    auto simit = types.named("Main.Simit");
    auto burek = types.named("Main.Burek");
    REQUIRE(simit);
    REQUIRE(burek);
    mir::LayoutTable table(types, izmir->module.target);
    CHECK(table.field_offsets(simit) == std::vector<uint64_t>{18, 0, 16, 8});
    CHECK(types.field_offset(simit, 3, izmir->module.target) == 8);
    CHECK_FALSE(types.field_offset(simit, 4, izmir->module.target));
    CHECK(table.payload_offset(burek) == 8);
    CHECK(types.payload_offset(burek, izmir->module.target) == 8);
    CHECK(table.layout(simit)->size == 24);
    auto pair = types.record(simit).fields[3].type;
    CHECK(table.field_offsets(pair) == std::vector<uint64_t>{4, 0});
    CHECK(table.field_offsets(mir::builtin(mir::Builtin::I64)).empty());
#ifdef YUGO_HAS_LLVM
    Diagnostics diagnostics;
    auto object = emit_llvm(izmir->module, izmir->sources, diagnostics);
    INFO(diagnostics.render_text(izmir->sources));
    CHECK(object.success);
#endif
}
TEST_CASE("the reusable build API links and reports failures as diagnostics",
          "[debugging][build]") {
    auto skopje =
        compile_for_host({{"skopje.yugo", "func main() -> Int { print(\"Vardar\")\n return 67 }"}});
    REQUIRE(skopje->ok());
    TempDirectory directory;
    BuildOptions options;
    options.output = directory.path() / "skopje";
    options.backend.optimization = 2;
    auto built = build_executable(*skopje, options);
#ifdef YUGO_HAS_LLVM
    INFO(skopje->diagnostics.render_text(skopje->sources));
    REQUIRE(built.success);
    CHECK(built.executable == options.output);
    auto ran = run_process({built.executable.string()});
    CHECK(ran.exit_code == 67);
    CHECK(ran.out == "Vardar\n");
    bool linked = false;
    for (const auto& timing : skopje->timings) {
        linked |= timing.phase == "link";
    }
    CHECK(linked);
    options.runtime = directory.path() / "missing-runtime.a";
    options.output = directory.path() / "missing";
    CHECK_FALSE(build_executable(*skopje, options).success);
    REQUIRE(skopje->diagnostics.has_errors());
    CHECK(skopje->diagnostics.all().back().code == "E0301");
#else
    CHECK_FALSE(built.success);
    CHECK(skopje->diagnostics.all().back().code == "E0300");
#endif
}
