#include "yugo/build/graph.h"
#include "yugo/sha256.h"
#include "yugo/target.h"
#include <catch2/catch_test_macros.hpp>
#include <chrono>
#include <fstream>
#include <future>
#include <map>
#include <optional>
#include <sstream>

using namespace yugo;
namespace {
void write(const std::filesystem::path& path, std::string_view text) {
    std::filesystem::create_directories(path.parent_path());
    std::ofstream(path) << text;
}
std::string read(const std::filesystem::path& path) {
    std::string error;
    return read_file(path, error).value_or("");
}
build::Graph graph(std::string_view description, const build::Context& context) {
    Sources sources;
    Diagnostics diagnostics;
    auto file = sources.add("/edirne/graph.json", std::string(description));
    auto parsed = build::parse_graph(sources, file, diagnostics);
    REQUIRE(parsed);
    REQUIRE(build::lower(*parsed, context, diagnostics));
    REQUIRE(build::validate(*parsed, diagnostics));
    return *parsed;
}
build::ExecutionResult execute(const build::Graph& graph, const build::Context& context,
                               const build::ExecutionOptions& options = {}) {
    Diagnostics diagnostics;
    std::ostringstream out, err;
    auto result = build::execute(graph, context, options, diagnostics, out, err);
    INFO(err.str());
    std::string messages;
    for (const auto& d : diagnostics.all()) {
        messages += d.message + "\n";
    }
    INFO(messages);
    REQUIRE(result.success);
    return result;
}
}

TEST_CASE("build graphs reject cycles missing producers and escaping outputs", "[build]") {
    for (
        auto text :
        {R"({"version":1,"actions":[{"name":"edirne","kind":"group","dependencies":["varna"]}]})",
         R"({"version":1,"actions":[{"name":"edirne","kind":"group","dependencies":["varna"]},{"name":"varna","kind":"group","dependencies":["edirne"]}]})",
         R"({"version":1,"actions":[{"name":"edirne","arguments":["true"],"outputs":["../outside"]}]})",
         R"({"version":1,"actions":[{"name":"edirne","arguments":["true"],"outputs":["answer","answer"]}]})"}) {
        Sources sources;
        Diagnostics diagnostics;
        auto parsed = build::parse_graph(sources, sources.add("graph.json", text), diagnostics);
        REQUIRE(parsed);
        CHECK_FALSE(build::validate(*parsed, diagnostics));
        REQUIRE_FALSE(diagnostics.all().empty());
        CHECK(diagnostics.all().front().code == "E0561");
    }
}
TEST_CASE("Windows GUI mode only applies to Windows executables", "[build][windows]") {
    for (auto text : {
             R"({"version":1,"actions":[{"name":"edirne","kind":"shared-library",
            "target":"x86_64-windows","outputs":["edirne.dll"],"windows-gui":true}]})",
             R"({"version":1,"actions":[{"name":"izmir","kind":"yugo-object",
            "target":"x86_64-windows","outputs":["izmir.obj"],"windows-gui":true}]})",
             R"({"version":1,"actions":[{"name":"mostar","kind":"native-executable",
            "target":"arm64-linux","outputs":["mostar"],"windows-gui":true}]})"}) {
        Sources sources;
        Diagnostics diagnostics;
        auto plan = build::parse_graph(sources, sources.add("graph.json", text), diagnostics);
        REQUIRE(plan);
        CHECK_FALSE(build::lower(*plan, {}, diagnostics));
        REQUIRE(diagnostics.all().size() == 1);
        CHECK(diagnostics.all().front().code == "E0561");
        CHECK(diagnostics.all().front().message.find(".windows_gui()") != std::string::npos);
    }
}

TEST_CASE("build graph parser rejects malformed and oversized scalar fields", "[build]") {
    for (auto text : {"{}", "[]", "{", R"({"version":2,"actions":[]})",
                      R"({"version":1,"actions":[{"name":"edirne","arguments":67}]})",
                      R"({"version":1,"actions":[{"name":"edirne","timeout-ms":0}]})"}) {
        Sources sources;
        Diagnostics diagnostics;
        CHECK_FALSE(build::parse_graph(sources, sources.add("graph.json", text), diagnostics));
        CHECK(diagnostics.error_count() > 0);
    }
}
TEST_CASE("build depfiles decode spaces dollars continuations and phony rules", "[build]") {
    std::string error;
    auto paths = build::read_depfile(
        "edirne.o: edirne\\ file.h dollar$$.h \\\n varna.h\nedirne\\ file.h:\n", error);
    REQUIRE(paths);
    CHECK(*paths == std::vector<std::string>{"dollar$.h", "edirne file.h", "varna.h"});
    CHECK_FALSE(build::read_depfile("no rule", error));
}
TEST_CASE("file digests carry over between builds until a file changes", "[build]") {
    TempDirectory edirne;
    auto path = std::filesystem::canonical(edirne.path()) / "ohrid.txt";
    auto cache_file = edirne.path() / "digests.json";
    write(path, "67\n");
    std::string error;
    std::optional<std::string> first;
    {
        build::DigestCache digests(cache_file, 0);
        first = digests.file_digest(path, error);
        REQUIRE(first);
        REQUIRE(digests.save(error));
    }
    auto saved = read(cache_file);
    REQUIRE(saved.find(*first) != std::string::npos);
    write(cache_file, saved.replace(saved.find(*first), first->size(), std::string(64, 'a')));
    {
        build::DigestCache digests(cache_file, 0);
        CHECK(digests.file_digest(path, error) == std::string(64, 'a'));
    }
    // An edit that restores the size and mtime still changes the ctime, so it is read again.
    auto time = std::filesystem::last_write_time(path);
    write(path, "68\n");
    std::filesystem::last_write_time(path, time);
    build::DigestCache digests(cache_file, 0);
    auto second = digests.file_digest(path, error);
    REQUIRE(second);
    CHECK(second != first);
    CHECK(*second == sha256_hex("68\n"));
}
TEST_CASE("stable outputs preserve no-op results and detect restored mtime edits", "[build]") {
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    write(edirne.path() / "answer.txt", "67\n");
    auto plan = graph(
        R"({"version":1,"actions":[{"name":"varna","kind":"copy","sources":["answer.txt"],"outputs":["answer.out"]}]})",
        context);
    auto first = execute(plan, context);
    CHECK(first.executed == 1);
    CHECK(read(first.artifacts.at("varna")[0]) == "67\n");
    auto second = execute(plan, context);
    CHECK(second.reused == 1);
    CHECK(second.artifacts == first.artifacts);
    auto time = std::filesystem::last_write_time(edirne.path() / "answer.txt");
    write(edirne.path() / "answer.txt", "68\n");
    std::filesystem::last_write_time(edirne.path() / "answer.txt", time);
    auto third = execute(plan, context);
    CHECK(third.executed == 1);
    CHECK(third.artifacts == first.artifacts);
    CHECK(read(third.artifacts.at("varna")[0]) == "68\n");
    std::filesystem::remove(third.artifacts.at("varna")[0]);
    CHECK(execute(plan, context).executed == 1);
}
TEST_CASE("artifact references select producer closure and concurrent builds share results",
          "[build]") {
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    auto plan = graph(R"({"version":1,"actions":[
      {"name":"edirne","kind":"write","text":"67","outputs":["first"],"default":false},
      {"name":"varna","kind":"copy","sources":["{artifact:edirne}"],"outputs":["second"]},
      {"name":"sofia","arguments":["/usr/bin/false"],"default":false}]})",
                      context);
    build::ExecutionOptions options;
    options.targets = {"varna"};
    auto a = std::async(std::launch::async, [&] {
        Diagnostics diagnostics;
        std::ostringstream out, err;
        return build::execute(plan, context, options, diagnostics, out, err);
    });
    auto b = execute(plan, context, options);
    auto first = a.get();
    REQUIRE(first.success);
    CHECK(first.executed + b.executed == 2);
    CHECK(first.artifacts == b.artifacts);
    CHECK(read(b.artifacts.at("varna")[0]) == "67");
    CHECK_FALSE(b.artifacts.contains("sofia"));
}
TEST_CASE("failed actions and missing byproducts are never cached", "[build]") {
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    auto plan = graph(
        R"({"version":1,"actions":[{"name":"varna","arguments":["/usr/bin/true"],"outputs":["missing"]}]})",
        context);
    for (unsigned i = 0; i < 2; ++i) {
        Diagnostics diagnostics;
        std::ostringstream out, err;
        auto result = build::execute(plan, context, {}, diagnostics, out, err);
        CHECK_FALSE(result.success);
        CHECK(result.reused == 0);
        CHECK(diagnostics.all().front().code == "E0562");
    }
}
TEST_CASE("build content fingerprints include directory inventories and missing probes",
          "[build]") {
    TempDirectory edirne;
    auto directory = edirne.path() / "headers";
    std::filesystem::create_directory(directory);
    std::string error;
    auto empty = build::content_hash(directory, error);
    write(directory / "varna.h", "enum { answer = 67 };\n");
    auto added = build::content_hash(directory, error);
    REQUIRE(empty);
    REQUIRE(added);
    CHECK(empty != added);
    std::filesystem::remove(directory / "varna.h");
    CHECK(build::content_hash(directory, error) == empty);
}
TEST_CASE("test suites report skipped required missing and expected exits", "[build]") {
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    auto plan = graph(R"({"version":1,"actions":[],"tests":[
      {"name":"varna","arguments":["/usr/bin/true"],"resources":["gpu"]},
      {"name":"sofia","arguments":["missing-tool"],"enabled":false,"required":false},
      {"name":"edirne","arguments":["missing-tool"],"enabled":false,"required":true}]})",
                      context);
    Diagnostics diagnostics;
    std::ostringstream out, err;
    build::ExecutionResult built;
    auto report = context.directory / "reports/tests.json";
    auto all = build::select_suites(plan, {}, diagnostics);
    REQUIRE(all);
    CHECK(*all == std::vector<size_t>{0, 1, 2});
    CHECK_FALSE(build::run_tests(plan, context, built, {}, *all, report, diagnostics, out, err));
    CHECK(read(report).find("skipped") != std::string::npos);
    CHECK(read(report).find("failed") != std::string::npos);
    CHECK(read(report).find("\"seconds\"") != std::string::npos);
    CHECK(read(report.parent_path() / "tests.xml").find("<failure") != std::string::npos);
    CHECK(read(report.parent_path() / "tests.xml").find("time=\"") != std::string::npos);
    CHECK(out.str().find("1 passed, 1 failed, 1 skipped") != std::string::npos);
}
TEST_CASE("a suite's skip exit status reports it skipped", "[build]") {
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    auto plan = graph(R"({"version":1,"actions":[],"tests":[
      {"name":"ohrid","skip-exit":77,"arguments":["/bin/sh","-c","echo 'no Virtualization.framework' >&2; exit 77"]},
      {"name":"prespa","skip-exit":77,"arguments":["/bin/sh","-c","exit 1"]},
      {"name":"struga","skip-exit":77,"arguments":["/bin/sh","-c","exit 0"]}]})",
                      context);
    Diagnostics diagnostics;
    std::ostringstream out, err;
    build::ExecutionResult built;
    auto report = context.directory / "reports/tests.json";
    CHECK_FALSE(
        build::run_tests(plan, context, built, {}, {0, 1, 2}, report, diagnostics, out, err));
    auto text = out.str();
    INFO(text);
    CHECK(text.find("ohrid: skipped (exit 77: no Virtualization.framework)") != std::string::npos);
    CHECK(text.find("prespa: failed (exit 1") != std::string::npos);
    CHECK(text.find("1 passed, 1 failed, 1 skipped") != std::string::npos);
    CHECK(read(report).find("\"skipped\"") != std::string::npos);
    Sources sources;
    Diagnostics invalid;
    auto file = sources.add(
        "/edirne/graph.json",
        R"({"version":1,"tests":[{"name":"kotor","arguments":["true"],"skip-exit":0}]})");
    CHECK_FALSE(build::parse_graph(sources, file, invalid));
}
TEST_CASE("suite selection matches names and labels exactly or by glob", "[build]") {
    build::Context context;
    auto plan = graph(R"({"version":1,"actions":[],"tests":[
      {"name":"belgrade_hvf","arguments":["/usr/bin/true"],"labels":["hvf"]},
      {"name":"belgrade_jit","arguments":["/usr/bin/true"]},
      {"name":"skopje_hvf","arguments":["/usr/bin/true"]},
      {"name":"ohrid","arguments":["/usr/bin/true"],"labels":["slow"]}]})",
                      context);
    auto select = [&](std::vector<std::string> include, std::vector<std::string> exclude,
                      Diagnostics& diagnostics) {
        return build::select_suites(plan, {std::move(include), std::move(exclude)}, diagnostics);
    };
    auto expect = [&](std::vector<std::string> include, std::vector<std::string> exclude,
                      std::vector<size_t> indices) {
        Diagnostics diagnostics;
        auto selected = select(std::move(include), std::move(exclude), diagnostics);
        REQUIRE(selected);
        CHECK(*selected == indices);
        CHECK(diagnostics.all().empty());
    };
    expect({}, {}, {0, 1, 2, 3});
    expect({"belgrade_*"}, {}, {0, 1});
    expect({"*_hvf"}, {"skopje_*"}, {0});
    expect({"hvf"}, {}, {0});
    expect({"slow", "belgrade_jit"}, {}, {1, 3});
    expect({}, {"*_jit", "slow"}, {0, 2});
    expect({"*"}, {"belgrade*"}, {2, 3});
    for (auto [include, exclude] : {std::pair<std::string, std::string>{"tirana", ""},
                                    std::pair<std::string, std::string>{"", "durres"}}) {
        Diagnostics diagnostics;
        std::vector<std::string> in, out;
        if (!include.empty()) {
            in.push_back(include);
        }
        if (!exclude.empty()) {
            out.push_back(exclude);
        }
        CHECK_FALSE(select(in, out, diagnostics));
        REQUIRE(diagnostics.all().size() == 1);
        CHECK(diagnostics.all()[0].code == "E0563");
    }
    Diagnostics unmatched;
    auto partial = select({"tirana_*", "ohrid"}, {}, unmatched);
    REQUIRE(partial);
    CHECK(*partial == std::vector<size_t>{3});
    REQUIRE(unmatched.all().size() == 1);
    CHECK(unmatched.all()[0].code == "W0505");
    CHECK(unmatched.all()[0].severity == Severity::Warning);
    Diagnostics empty;
    CHECK_FALSE(select({"belgrade_*"}, {"*"}, empty));
    REQUIRE(empty.all().size() == 1);
    CHECK(empty.all()[0].message == "no suite matches the selection");
}
TEST_CASE("serial suites run alone and shared resources wait without spending deadlines",
          "[build]") {
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    // Each ordinary suite fails if the serial suite is running, and marks itself running;
    // the serial suite fails if any marker exists while it runs.
    auto ordinary = [](std::string_view name, std::string_view seconds) {
        return R"({"name":")" + std::string(name) +
               R"(","arguments":["/bin/sh","-c","test ! -e serial.running || exit 3; touch running.)" +
               std::string(name) + "; sleep " + std::string(seconds) + "; rm running." +
               std::string(name) + R"("]})";
    };
    auto serial =
        R"({"name":"skopje","serial":true,"arguments":["/bin/sh","-c",)"
        R"("touch serial.running; for i in 1 2 3; do ls running.* >/dev/null 2>&1 && exit 4; )"
        R"(sleep 0.1; done; rm serial.running"]})";
    auto plan = graph(R"({"version":1,"actions":[],"tests":[)" + ordinary("bitola", "0.3") + "," +
                          ordinary("prilep", "0.3") + "," + serial + "," +
                          ordinary("struga", "0.2") + "," + ordinary("kicevo", "0.2") + "]}",
                      context);
    Diagnostics diagnostics;
    std::ostringstream out, err;
    build::ExecutionResult built;
    build::ExecutionOptions options;
    options.jobs = 4;
    auto report = context.directory / "reports/tests.json";
    auto all = build::select_suites(plan, {}, diagnostics);
    REQUIRE(all);
    bool passed =
        build::run_tests(plan, context, built, options, *all, report, diagnostics, out, err);
    INFO(out.str() + err.str());
    CHECK(passed);
    auto text = out.str();
    auto at = [&](std::string_view name) { return text.find(std::string(name) + ": passed ("); };
    REQUIRE(at("skopje") != std::string::npos);
    CHECK(at("bitola") < at("skopje"));
    CHECK(at("prilep") < at("skopje"));
    CHECK(at("skopje") < at("struga"));
    CHECK(at("skopje") < at("kicevo"));
    CHECK(text.find("5 passed, 0 failed, 0 skipped") != std::string::npos);

    auto shared = graph(R"({"version":1,"actions":[],"tests":[
      {"name":"kotor","resources":["port"],"timeout-ms":10000,
       "arguments":["/bin/sh","-c","touch kotor.running; sleep 0.8; rm kotor.running"]},
      {"name":"budva","resources":["port"],"timeout-ms":400,
       "arguments":["/bin/sh","-c","test ! -e kotor.running"]}]})",
                        context);
    std::ostringstream shared_out, shared_err;
    options.jobs = 2;
    bool shared_passed = build::run_tests(shared, context, built, options, {0, 1}, report,
                                          diagnostics, shared_out, shared_err);
    INFO(shared_out.str() + shared_err.str());
    CHECK(shared_passed);
    CHECK(shared_out.str().find("2 passed, 0 failed, 0 skipped") != std::string::npos);
}
TEST_CASE("installation refuses unmanaged prefixes and supports relocation", "[build]") {
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    auto plan = graph(
        R"({"version":1,"actions":[{"name":"varna","kind":"write","text":"67","outputs":["answer"]}],
      "install":[{"source":"{artifact:varna}","destination":"share/answer"}]})",
        context);
    auto built = execute(plan, context);
    Diagnostics diagnostics;
    auto prefix = edirne.path() / "install";
    REQUIRE(build::install(plan, context, built, prefix, diagnostics));
    CHECK(read(prefix / "share/answer") == "67");
    std::filesystem::rename(prefix, edirne.path() / "relocated");
    CHECK(read(edirne.path() / "relocated/share/answer") == "67");
    write(prefix / "unrelated", "keep");
    CHECK_FALSE(build::install(plan, context, built, prefix, diagnostics));
    CHECK(read(prefix / "unrelated") == "keep");
}

TEST_CASE("build descriptions preserve executable semantics when serialized", "[build]") {
    build::Context context;
    auto plan = graph(
        R"({"version":1,"pools":{"bosporus":1},"actions":[{"name":"edirne","kind":"write","text":"67","outputs":["value"],"default":false,"pool":"bosporus","environment":{"EDIRNE":"67"}}],"tests":[{"name":"varna","arguments":["{artifact:edirne}"],"expected-exit":67,"runner":["env"],"resources":["gpu"],"labels":["native"],"required":false,"enabled":false,"unavailable":"fixture"}],"install":[{"source":"{artifact:edirne}","destination":"bin/value"}]})",
        context);
    auto description = build::describe(plan);
    CHECK(description.integer_field("version") == 1);
    REQUIRE(description.find("actions"));
    CHECK(description.find("actions")->items()[0].string_field("name") == "edirne");
    Sources sources;
    Diagnostics diagnostics;
    auto loaded =
        build::parse_graph(sources, sources.add("graph.json", description.dump()), diagnostics);
    REQUIRE(loaded);
    CHECK(build::validate(*loaded, diagnostics));
    CHECK(loaded->tests[0].expected_exit == 67);
    CHECK(loaded->tests[0].runner == std::vector<std::string>{"env"});
    CHECK_FALSE(loaded->tests[0].enabled);
    CHECK(loaded->install[0].destination == "bin/value");
    CHECK(loaded->actions[0].environment == plan.actions[0].environment);
}
TEST_CASE("build graphs reject invalid artifact indices and overlapping paths", "[build]") {
    for (
        auto text :
        {R"({"version":1,"actions":[{"name":"edirne","arguments":["true"],"outputs":["a"]},{"name":"varna","arguments":["{artifact:edirne:67}"]}]})",
         R"({"version":1,"actions":[{"name":"edirne","arguments":["true"],"outputs":["a","a/b"]}]})",
         R"({"version":1,"actions":[{"name":"edirne","arguments":["true"],"outputs":["a","A"]}]})",
         R"({"version":1,"actions":[],"install":[{"source":"{artifact:missing}","destination":"a"}]})",
         R"({"version":1,"actions":[{"name":"edirne","arguments":["@copy","a"],"outputs":["b"]}]})"}) {
        Sources sources;
        Diagnostics diagnostics;
        auto loaded = build::parse_graph(sources, sources.add("graph.json", text), diagnostics);
        REQUIRE(loaded);
        CHECK_FALSE(build::validate(*loaded, diagnostics));
    }
}
TEST_CASE("uncached generators with identical output preserve downstream cache hits", "[build]") {
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    auto plan = graph(
        R"({"version":1,"actions":[{"name":"edirne","kind":"write","text":"67","outputs":["a"],"cache":false},{"name":"varna","kind":"copy","sources":["{artifact:edirne}"],"outputs":["b"]}]})",
        context);
    auto first = execute(plan, context);
    auto next = execute(plan, context);
    CHECK(next.executed == 1);
    CHECK(next.reused == 1);
    CHECK(first.artifacts == next.artifacts);
    for (const auto& event : next.events.items()) {
        CHECK(event.find("target")->is_string());
        CHECK(event.find("success")->is_bool());
    }
}
TEST_CASE("native depfiles invalidate header contents and cache warning output", "[build]") {
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    write(edirne.path() / "ankara.h", "#define ANKARA_VALUE 67\n");
    write(
        edirne.path() / "ankara.c",
        "#include \"ankara.h\"\n#warning varna_notice\nint ankara(void) {return ANKARA_VALUE;}\n");
    auto plan = graph(
        R"({"version":1,"actions":[{"name":"ankara","kind":"native-object","sources":["ankara.c"],"outputs":["ankara.o"]}]})",
        context);
    CHECK(execute(plan, context).executed == 1);
    Diagnostics diagnostics;
    std::ostringstream out, err;
    auto cached = build::execute(plan, context, {}, diagnostics, out, err);
    REQUIRE(cached.success);
    CHECK(cached.reused == 1);
    CHECK(err.str().find("varna_notice") != std::string::npos);
    auto time = std::filesystem::last_write_time(edirne.path() / "ankara.h");
    write(edirne.path() / "ankara.h", "#define ANKARA_VALUE 68\n");
    std::filesystem::last_write_time(edirne.path() / "ankara.h", time);
    CHECK(execute(plan, context).executed == 1);
}
TEST_CASE("snapshot identity checks both manifest and content", "[build]") {
    TempDirectory edirne;
    write(edirne.path() / "tool", "67");
    auto manifest = json::Value::object();
    auto files = json::Value::object();
    files.set("tool", sha256_hex("67"));
    manifest.set("sha256", files);
    auto text = manifest.dump();
    write(edirne.path() / "snapshot.json", text);
    std::string error;
    CHECK(build::verify_snapshot(edirne.path(), sha256_hex(text), error));
    write(edirne.path() / "tool", "68");
    CHECK_FALSE(build::verify_snapshot(edirne.path(), sha256_hex(text), error));
    CHECK_FALSE(build::verify_snapshot(edirne.path(), std::string(64, '0'), error));
}
TEST_CASE("action deadlines and cancellation do not publish generations", "[build]") {
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    auto plan = graph(
        R"({"version":1,"actions":[{"name":"edirne","arguments":["/bin/sleep","2"],"timeout-ms":20,"outputs":["answer"]}]})",
        context);
    Diagnostics diagnostics;
    std::ostringstream out, err;
    CHECK_FALSE(build::execute(plan, context, {}, diagnostics, out, err).success);
    CHECK(diagnostics.error_count() == 1);
    build::ExecutionOptions options;
    options.cancelled = [] { return true; };
    Diagnostics cancelled;
    CHECK_FALSE(build::execute(plan, context, options, cancelled, out, err).success);
    CHECK(cancelled.error_count() == 1);
}
TEST_CASE("output directory symlinks cannot escape a generation", "[build]") {
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    write(edirne.path() / "outside", "67");
    auto plan = graph(
        R"({"version":1,"actions":[{"name":"edirne","arguments":["/bin/ln","-s","{root}/outside","{out}/answer"],"outputs":["answer"]}]})",
        context);
    Diagnostics diagnostics;
    std::ostringstream out, err;
    CHECK_FALSE(build::execute(plan, context, {}, diagnostics, out, err).success);
    CHECK(diagnostics.error_count() == 1);
}

TEST_CASE("system library discovery propagates versioned compile and link interfaces", "[build]") {
    if (!run_process({"pkg-config", "--version"}, 10).ok()) {
        SKIP("pkg-config is not installed");
    }
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    write(edirne.path() / "ankara.c", "int ankara_value(void) {return 67;}\n");
    write(edirne.path() / "consumer.c",
          "int ankara_value(void); int main(void) {return ankara_value();}\n");
    auto plan = graph(R"({"version":1,"actions":[
      {"name":"object","kind":"native-object","sources":["ankara.c"],"outputs":["ankara.o"]},
      {"name":"archive","kind":"archive","sources":["{artifact:object}"],"outputs":["libankara.a"]},
      {"name":"metadata","kind":"write","outputs":["ankara.pc"],"text":"libdir={artifact:archive:0:dir}\nName: ankara\nDescription: Balkan fixture\nVersion: 0.1.0\nLibs: -L${libdir} -lankara\nCflags:\n"},
      {"name":"system","kind":"pkg-config","package":"ankara","minimum-version":"0.1","outputs":["cflags.rsp","links.rsp","identity.json"],"environment":{"PKG_CONFIG_PATH":"{artifact:metadata:0:dir}"}},
      {"name":"consumer","kind":"native-executable","sources":["consumer.c"],"outputs":["consumer"],"uses":["system"]}
    ]})",
                      context);
    auto first = execute(plan, context);
    CHECK(run_process({first.artifacts.at("consumer")[0].string()}, 10).exit_code == 67);
    auto second = execute(plan, context);
    CHECK(second.executed == 0);
    CHECK(second.reused == 5);
}
TEST_CASE("Yugo consumers receive only the link interface of native libraries", "[build]") {
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    context.compiler = "/edirne/yugoc";
    std::filesystem::create_directories(edirne.path() / "sdk");
    write(edirne.path() / "sdk/SDKSettings.json", "{}");
    auto sdk = (edirne.path() / "sdk").string();
    auto plan = graph(R"({"version":1,"actions":[
      {"name":"system","kind":"pkg-config","package":"mostar","outputs":["cflags.rsp","links.rsp","identity.json"]},
      {"name":"archive","kind":"archive","sources":["mostar.o"],"outputs":["libmostar.a"],
       "interface-libraries":["z"],"interface-frameworks":["Hypervisor"],
       "interface-includes":["include"],"interface-flags":["-DMOSTAR=67"]},
      {"name":"program","kind":"yugo-executable","sources":["main.yugo"],"outputs":["sarajevo"],"uses":["system","archive"]},
      {"name":"object","kind":"yugo-object","sources":["main.yugo"],"outputs":["main.o"],"uses":["system","archive"]},
      {"name":"bindings","kind":"bindgen","sources":["mostar.h"],"outputs":["mostar.yugo","helpers.c","metadata.json"],
       "standard":"gnu17","clang":"/edirne/clang","sysroot":")" +
                          sdk + R"(","uses":["system","archive"]},
      {"name":"native","kind":"native-object","sources":["mostar.c"],"outputs":["native.o"],"uses":["system"]},
      {"name":"bundle","kind":"archive","sources":["{artifact:native}"],"outputs":["libbundle.a"],"uses":["system","archive"]},
      {"name":"tool","kind":"native-executable","sources":["tool.c"],"outputs":["tool"],"uses":["bundle"]},
      {"name":"bindings_default","kind":"bindgen","target":"arm64-apple-macosx","sources":["mostar.h"],"outputs":["a.yugo","a.c","a.json"]},
      {"name":"bindings_15","kind":"bindgen","target":"arm64-apple-macosx","deployment-target":"15.0","sources":["mostar.h"],"outputs":["a.yugo","a.c","a.json"]},
      {"name":"bindings_intel","kind":"bindgen","target":"x86_64-macos","deployment-target":"15.2","sources":["mostar.h"],"outputs":["a.yugo","a.c","a.json"]}
    ]})",
                      context);
    auto arguments = [&](std::string_view name) {
        for (const auto& action : plan.actions) {
            if (action.name == name) {
                return action.arguments;
            }
        }
        FAIL("no action " << name);
        return std::vector<std::string>{};
    };
    auto has = [](const std::vector<std::string>& values, std::vector<std::string> run) {
        return std::search(values.begin(), values.end(), run.begin(), run.end()) != values.end();
    };
    auto contains = [](const std::vector<std::string>& values, std::string_view text) {
        return std::any_of(values.begin(), values.end(),
                           [&](const auto& value) { return value.find(text) != value.npos; });
    };
    auto program = arguments("program");
    CHECK(has(program, {"--link-object", "@{artifact:system:1}"}));
    CHECK(has(program, {"--link-object", "{artifact:archive}"}));
    CHECK(has(program, {"--link-object", "-lz"}));
    CHECK(has(program, {"--link-object", "-framework", "--link-object", "Hypervisor"}));
    CHECK_FALSE(contains(program, "{artifact:system:0}"));
    CHECK_FALSE(contains(program, "-DMOSTAR"));
    CHECK_FALSE(contains(program, "include"));
    auto object = arguments("object");
    CHECK_FALSE(contains(object, "--link-object"));
    CHECK_FALSE(contains(object, "{artifact:system:0}"));
    auto bindings = arguments("bindings");
    CHECK(has(bindings, {"--std", "gnu17"}));
    CHECK(has(bindings, {"--clang", "/edirne/clang"}));
    CHECK(has(bindings, {"--c-arg", "-isysroot", "--c-arg", sdk}));
    CHECK(has(bindings, {"--c-arg", "@{artifact:system:0}"}));
    CHECK(has(bindings, {"--c-arg", "-Iinclude"}));
    CHECK(has(bindings, {"--c-arg", "-DMOSTAR=67"}));
    auto native = arguments("native");
    CHECK(has(native, {"@{artifact:system:0}"}));
    CHECK_FALSE(contains(native, "{artifact:system:1}"));
    auto bundle = arguments("bundle");
    CHECK_FALSE(contains(bundle, "{artifact:system"));
    CHECK_FALSE(contains(bundle, "{artifact:archive}"));
    auto tool = arguments("tool");
    CHECK(has(tool, {"@{artifact:system:1}"}));
    CHECK(has(tool, {"{artifact:archive}"}));
    CHECK(has(arguments("bindings_default"),
              {"--target", "arm64-apple-macosx" + std::string(default_macos_deployment_target())}));
    CHECK(has(arguments("bindings_15"), {"--target", "arm64-apple-macosx15.0"}));
    CHECK(has(arguments("bindings_intel"), {"--target", "x86_64-apple-macosx15.2"}));
    for (const auto& action : plan.actions) {
        if (action.name == "bindings") {
            CHECK(std::find(action.inputs.begin(), action.inputs.end(),
                            (edirne.path() / "sdk/SDKSettings.json").string()) !=
                  action.inputs.end());
            CHECK(std::find(action.inputs.begin(), action.inputs.end(), sdk) ==
                  action.inputs.end());
        }
    }
}
TEST_CASE("response files split like pkg-config output", "[build]") {
    auto words = build::split_arguments("-I/opt/izmir -DTEXT=\"two words\" 'a b'\\ c \"\"\n");
    REQUIRE(words);
    CHECK(*words == std::vector<std::string>{"-I/opt/izmir", "-DTEXT=two words", "a b c", ""});
    CHECK_FALSE(build::split_arguments("-DTEXT=\"open"));
    CHECK_FALSE(build::split_arguments("trailing\\"));
}
TEST_CASE("native libraries compile every source with the library's settings", "[build]") {
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    write(edirne.path() / "native/bitola.c", "int bitola(void) {return BASE;}\n");
    write(edirne.path() / "native/ohrid.c", "int ohrid(void) {return BASE / 10;}\n");
    write(edirne.path() / "main.c",
          "int bitola(void); int ohrid(void);\nint main(void) {return bitola() + ohrid() + 1;}\n");
    auto plan = graph(R"({"version":1,"actions":[
      {"name":"lakes","kind":"native-library","sources":["native/bitola.c","native/ohrid.c"],
       "defines":["BASE=60"],"flags":["-Wall","-Werror"],"outputs":["liblakes.a"]},
      {"name":"tool","kind":"native-executable","sources":["main.c"],"outputs":["tool"],"uses":["lakes"]}]})",
                      context);
    for (const auto* name : {"lakes/0", "lakes/1"}) {
        auto found = std::find_if(plan.actions.begin(), plan.actions.end(),
                                  [&](const auto& action) { return action.name == name; });
        REQUIRE(found != plan.actions.end());
        CHECK(found->kind == "native-object");
        CHECK(std::find(found->arguments.begin(), found->arguments.end(), "-DBASE=60") !=
              found->arguments.end());
    }
    auto built = execute(plan, context);
    CHECK(run_process({built.artifacts.at("tool")[0].string()}, 10).exit_code == 67);
}
TEST_CASE("system library discovery says why a package does not qualify", "[build]") {
    if (!run_process({"pkg-config", "--version"}, 10).ok()) {
        SKIP("pkg-config is not installed");
    }
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    write(edirne.path() / "pc/ankara.pc",
          "Name: ankara\nDescription: Balkan fixture\nVersion: 0.1.0\nLibs:\nCflags:\n");
    auto failure = [&](std::string_view package, std::string_view minimum) {
        auto plan = graph(
            R"({"version":1,"actions":[{"name":"system","kind":"pkg-config","package":")" +
                std::string(package) + R"(","minimum-version":")" + std::string(minimum) +
                R"(","outputs":["cflags.rsp","links.rsp","identity.json"],"environment":{"PKG_CONFIG_PATH":"{root}/pc"}}]})",
            context);
        Diagnostics diagnostics;
        std::ostringstream out, err;
        CHECK_FALSE(build::execute(plan, context, {}, diagnostics, out, err).success);
        std::string messages;
        for (const auto& d : diagnostics.all()) {
            messages += d.message + "\n";
        }
        return messages;
    };
    CHECK(failure("ankara", "9.0").find("found ankara 0.1.0, but 9.0 or newer is required") !=
          std::string::npos);
    CHECK(failure("tirana", "1.0").find("cannot find package 'tirana'") != std::string::npos);
}
namespace {
struct TimedBuffer : std::stringbuf {
    std::optional<std::chrono::steady_clock::time_point> first;
    std::streamsize xsputn(const char* s, std::streamsize n) override {
        if (!first && n > 0) {
            first = std::chrono::steady_clock::now();
        }
        return std::stringbuf::xsputn(s, n);
    }
};
}
TEST_CASE("console actions show output as they run and one at a time", "[build]") {
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    auto console = [](std::string_view name) {
        return R"({"name":")" + std::string(name) +
               R"(","console":true,"arguments":["/bin/sh","-c","test ! -e running || exit 3; touch running; echo )" +
               std::string(name) + R"(; sleep 0.4; rm running"]})";
    };
    auto plan = graph(
        R"({"version":1,"actions":[)" + console("ohrid") + "," + console("prespa") + "]}", context);
    TimedBuffer buffer;
    std::ostream out(&buffer);
    std::ostringstream err;
    Diagnostics diagnostics;
    build::ExecutionOptions options;
    options.jobs = 2;
    auto result = build::execute(plan, context, options, diagnostics, out, err);
    auto finished = std::chrono::steady_clock::now();
    INFO(buffer.str() + err.str());
    REQUIRE(result.success);
    CHECK(buffer.str().find("ohrid\n") != std::string::npos);
    CHECK(buffer.str().find("prespa\n") != std::string::npos);
    REQUIRE(buffer.first);
    CHECK(finished - *buffer.first > std::chrono::milliseconds(500));
}
TEST_CASE("output names collide only within one action", "[build]") {
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    auto plan = graph(R"({"version":1,"actions":[
      {"name":"varna","kind":"write","text":"67","outputs":["answer"]},
      {"name":"sofia","kind":"copy","sources":["{artifact:varna}"],"outputs":["answer"]}]})",
                      context);
    auto built = execute(plan, context);
    CHECK(read(built.artifacts.at("sofia")[0]) == "67");
    CHECK(built.artifacts.at("sofia")[0] != built.artifacts.at("varna")[0]);
    for (std::string_view outputs :
         {R"(["answer","answer"])", R"(["answer","ANSWER"])", R"(["lake","lake/ohrid"])"}) {
        Sources sources;
        Diagnostics diagnostics;
        auto file = sources.add(
            "/edirne/graph.json",
            R"({"version":1,"actions":[{"name":"varna","kind":"write","text":"67","outputs":)" +
                std::string(outputs) + "}]}");
        auto parsed = build::parse_graph(sources, file, diagnostics);
        REQUIRE(parsed);
        CAPTURE(outputs);
        CHECK_FALSE(build::validate(*parsed, diagnostics));
        CHECK(diagnostics.all().front().code == "E0561");
    }
}
TEST_CASE("a generated module directory rebuilds only the readers of a changed file", "[build]") {
    TempDirectory edirne;
    auto root = std::filesystem::canonical(edirne.path());
    build::Context context;
    context.root = root;
    context.directory = root / "build";
    write(root / "gen/ohrid.yugo", "public func ohrid() -> Int { return 67 }\n");
    write(root / "gen/prespa.yugo", "public func prespa() -> Int { return 67 }\n");
    write(root / "reader.py", R"(import hashlib, json, os, sys
out, directory, name = sys.argv[1], os.path.realpath(sys.argv[2]), sys.argv[3]
source = os.path.join(directory, name)
data = open(source, 'rb').read()
open(os.path.join(out, name + '.out'), 'wb').write(data)
members = sorted(n for n in os.listdir(directory) if n.endswith('.yugo'))
json.dump({'kind': 'yugo.dependencies', 'schemaVersion': 1, 'outputs': [],
           'files': [{'path': source, 'role': 'module',
                      'sha256': hashlib.sha256(data).hexdigest()}],
           'directories': [{'path': directory, 'module': True, 'members': members}],
           'absent': [], 'modules': []},
          open(os.path.join(out, 'inputs.json'), 'w'))
)");
    auto reader = [](std::string_view name) {
        return R"({"name":")" + std::string(name) +
               R"(_reader","arguments":["python3","reader.py","{out}","{artifact:modules:0:dir}",")" +
               std::string(name) + R"(.yugo"],"inputs":["reader.py"],"outputs":[")" +
               std::string(name) + R"(.yugo.out"],"dependency-record":"inputs.json"})";
    };
    auto plan = graph(R"({"version":1,"actions":[
      {"name":"modules","kind":"copy","sources":["gen/ohrid.yugo","gen/prespa.yugo"],
       "outputs":["lake/ohrid.yugo","lake/prespa.yugo"]},)" +
                          reader("ohrid") + "," + reader("prespa") + "]}",
                      context);
    auto first = execute(plan, context);
    CHECK(first.executed == 3);
    CHECK(execute(plan, context).reused == 3);
    write(root / "gen/prespa.yugo", "public func prespa() -> Int { return 68 }\n");
    auto edited = execute(plan, context);
    std::map<std::string, std::string> reasons;
    for (const auto& event : edited.events.items()) {
        reasons[std::string(event.string_field("target").value_or(""))] =
            std::string(event.string_field("reason").value_or(""));
    }
    INFO(edited.events.dump());
    CHECK(edited.executed == 2);
    CHECK(reasons["ohrid_reader"] == "inputs and outputs match");
    CHECK(reasons["prespa_reader"] ==
          (root / "build/actions/modules/out/lake/prespa.yugo").string() + " changed");
    CHECK(read(edited.artifacts.at("prespa_reader")[0]) ==
          "public func prespa() -> Int { return 68 }\n");
}
TEST_CASE("dependency records key results on what the tool read", "[build]") {
    TempDirectory edirne;
    auto root = std::filesystem::canonical(edirne.path());
    build::Context context;
    context.root = root;
    context.directory = root / "build";
    write(root / "lake/ohrid.yugo", "public func ohrid() -> Int { return 67 }\n");
    write(root / "record.py", R"(import hashlib, json, os, sys
out = sys.argv[1]
root = os.path.realpath(os.getcwd())
with open(os.path.join(root, 'count.txt'), 'a') as count:
    count.write('x')
lake = os.path.join(root, 'lake')
source = os.path.join(lake, 'ohrid.yugo')
data = open(source, 'rb').read()
race = os.path.join(root, 'race')
if os.path.exists(race):
    os.remove(race)
    with open(source, 'ab') as edited:
        edited.write(b'// edited while the tool ran\n')
open(os.path.join(out, 'ohrid.out'), 'wb').write(data)
members = sorted(n for n in os.listdir(lake)
                 if n.endswith('.yugo') and os.path.isfile(os.path.join(lake, n)))
json.dump({'kind': 'yugo.dependencies', 'schemaVersion': 1, 'outputs': [],
           'files': [{'path': source, 'role': 'module',
                      'sha256': hashlib.sha256(data).hexdigest()}],
           'directories': [{'path': lake, 'module': True, 'members': members}],
           'absent': [p for p in [os.path.join(root, 'early', 'lake')] if not os.path.exists(p)],
           'modules': []},
          open(os.path.join(out, 'inputs.json'), 'w'))
)");
    auto plan = graph(
        R"({"version":1,"actions":[{"name":"ohrid","arguments":["python3","record.py","{out}"],"inputs":["record.py"],"outputs":["ohrid.out"],"dependency-record":"inputs.json"}]})",
        context);
    auto count = [&] { return read(root / "count.txt").size(); };
    auto reason = [](const build::ExecutionResult& result) {
        return std::string(result.events.items()[0].string_field("reason").value_or(""));
    };
    auto first = execute(plan, context);
    CHECK(first.executed == 1);
    CHECK(count() == 1);
    CHECK(execute(plan, context).reused == 1);
    write(root / "lake/.ohrid.yugo.swp", "swap");
    CHECK(execute(plan, context).reused == 1);
    write(root / "lake/prespa.yugo", "public func prespa() -> Int { return 67 }\n");
    auto member = execute(plan, context);
    CHECK(member.executed == 1);
    CHECK(reason(member) ==
          "module files were added to or removed from " + (root / "lake").string());
    std::filesystem::create_directories(root / "early/lake");
    auto shadow = execute(plan, context);
    CHECK(shadow.executed == 1);
    CHECK(reason(shadow) == (root / "early/lake").string() + " appeared");
    auto path = root / "lake/ohrid.yugo";
    auto time = std::filesystem::last_write_time(path);
    write(path, "public func ohrid() -> Int { return 68 }\n");
    std::filesystem::last_write_time(path, time);
    auto edit = execute(plan, context);
    CHECK(edit.executed == 1);
    CHECK(reason(edit) == path.string() + " changed");
    // An edit while the tool runs: the result is keyed to the bytes the tool read, so the
    // next build runs it again instead of reusing a result of the old bytes.
    write(root / "race", "");
    write(path, "public func ohrid() -> Int { return 67 }\n");
    auto runs = count();
    CHECK(execute(plan, context).executed == 1);
    auto again = execute(plan, context);
    CHECK(again.executed == 1);
    CHECK(read(again.artifacts.at("ohrid")[0]).ends_with("// edited while the tool ran\n"));
    CHECK(count() == runs + 2);
    CHECK(execute(plan, context).reused == 1);
}
namespace {
std::vector<std::pair<std::string, std::string>> parse_report(std::string_view description) {
    Sources sources;
    Diagnostics diagnostics;
    auto file = sources.add("/edirne/graph.json", std::string(description));
    build::parse_graph(sources, file, diagnostics);
    diagnostics.publish_warnings();
    std::vector<std::pair<std::string, std::string>> report;
    for (const auto& d : diagnostics.all()) {
        auto text = d.message;
        for (const auto& note : d.notes) {
            text += " | " + note;
        }
        report.emplace_back(d.code, text);
    }
    return report;
}
}
TEST_CASE("the graph schema names unknown and mistyped properties per kind", "[build]") {
    using Report = std::vector<std::pair<std::string, std::string>>;
    CHECK(parse_report(R"({"version":1,"actions":[
      {"name":"ohrid","kind":"yugo-executable","sources":["main.yugo"],"outputs":["ohrid"],
       "optimisation":"2"}]})") ==
          Report{{"E0561", "unknown property 'optimisation' for yugo-executable 'ohrid' | did "
                           "you mean 'optimization'?"}});
    CHECK(parse_report(R"({"version":1,"actions":[
      {"name":"prespa","kind":"archive","sources":["a.o"],"outputs":["libp.a"],"frameworks":["Metal"]}]})")
              .front()
              .second.starts_with("unknown property 'frameworks' for archive 'prespa'"));
    CHECK(parse_report(R"({"version":1,"actions":[
      {"name":"vardar","kind":"command","arguments":["true"],"outputs":["x"],"console":"yes"}]})") ==
          Report{{"E0561", "property 'console' of command 'vardar' must be a boolean"}});
    CHECK(parse_report(R"({"version":1,"actions":[],"tests":[
      {"name":"struga","arguments":["true"],"timout-ms":5}]})") ==
          Report{{"E0561", "unknown property 'timout-ms' for suite 'struga' | did you mean "
                           "'timeout-ms'?"}});
    CHECK(parse_report(R"({"version":1,"actions":[],"install":[{"source":"a","destination":"b",
      "modes":420}]})") ==
          Report{{"E0561", "unknown property 'modes' for install entry | did you mean 'mode'?"}});
    CHECK(parse_report(R"({"version":1,"actions":[],"suites":[]})").front().second ==
          "unknown build graph entry 'suites'");
    CHECK(parse_report(R"({"version":1,"actions":[
      {"name":"recipe/symbol","kind":"write","outputs":["s.txt"],"text":"67","default":false,
       "directory":"/tools","build-source-package":"recipe"}]})")
              .empty());
}
TEST_CASE("near-miss build tokens are warnings and other braces are text", "[build]") {
    using Report = std::vector<std::pair<std::string, std::string>>;
    CHECK(parse_report(R"({"version":1,"actions":[
      {"name":"ohrid","kind":"command","arguments":["{toolchian:pinned}/bin/yugoc","{pubish}/x"],
       "outputs":["x"]}]})") ==
          Report{{"W0506", "'{toolchian:' and '{pubish}' in command 'ohrid' are not build "
                           "tokens | did you mean '{toolchain:' for '{toolchian:'? | did you mean "
                           "'{publish}' for '{pubish}'?"}});
    CHECK(parse_report(R"({"version":1,"actions":[
      {"name":"bitola","kind":"command","outputs":["x"],
       "arguments":["sh","-c","echo ${HOME:-/} {x:>4} {} {\"a\":1} { return 0; } {out}"]},
      {"name":"prilep","kind":"write","outputs":["p.c"],"text":"int {toolchian} = 67;"}]})")
              .empty());
}
TEST_CASE("signed products link unsigned and sign under their own name", "[build]") {
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    context.compiler = "/edirne/yugoc";
    write(edirne.path() / "hvf.entitlements", "<plist/>");
    auto plan = graph(R"({"version":1,"actions":[
      {"name":"skopjemu","kind":"yugo-executable","sources":["main.yugo"],"outputs":["skopjemu"],
       "entitlements":"hvf.entitlements","description":"the Arm virt emulator"},
      {"name":"bundle","kind":"copy","sources":["{artifact:skopjemu}"],"outputs":["app/skopjemu"]}]})",
                      context);
    REQUIRE(plan.names.contains("skopjemu/unsigned"));
    const auto& sign = plan.actions[plan.names.at("skopjemu").value - 1];
    const auto& link = plan.actions[plan.names.at("skopjemu/unsigned").value - 1];
    CHECK(sign.kind == "sign");
    CHECK(link.kind == "yugo-executable");
    CHECK(link.generated);
    CHECK_FALSE(sign.generated);
    CHECK(sign.properties.string_field("description") == "the Arm virt emulator");
    const auto& bundle = plan.actions[plan.names.at("bundle").value - 1];
    CHECK(bundle.prerequisites.size() == 1);
    CHECK(bundle.prerequisites.front() == plan.names.at("skopjemu"));
}
TEST_CASE("an artifact's directory token expands for index zero", "[build]") {
    TempDirectory edirne;
    build::Context context;
    context.root = edirne.path();
    context.directory = edirne.path() / "build";
    auto plan = graph(R"({"version":1,"actions":[
      {"name":"lake","kind":"write","outputs":["deep/ohrid.txt"],"text":"67"},
      {"name":"where","kind":"command","outputs":["where.txt"],
       "arguments":["/bin/sh","-c","ls {artifact:lake:dir} > {out}/where.txt"]}]})",
                      context);
    auto result = execute(plan, context);
    CHECK(read(result.artifacts.at("where").front()) == "ohrid.txt\n");
}

TEST_CASE("directory dependencies distinguish recursive and direct membership",
          "[build][recursive-layout]") {
    TempDirectory skopje;
    auto root = std::filesystem::canonical(skopje.path());
    auto directory = root / "han";
    write(directory / "izmir.yugo", "\n");
    std::string error;
    auto record = [&](int version, std::string children) {
        return build::read_dependency_record(
            "{\"kind\":\"yugo.dependencies\",\"schemaVersion\":" + std::to_string(version) +
                ",\"directories\":[{\"path\":" + json_quote(directory.string()) +
                ",\"members\":[\"izmir.yugo\"]" + children + "}]}",
            error);
    };
    auto direct = record(1, "");
    auto recursive = record(2, ",\"children\":[]");
    REQUIRE(direct);
    REQUIRE(recursive);
    REQUIRE(direct->size() == 1);
    REQUIRE(recursive->size() == 1);
    auto current = [&](const build::RecordedInput& input) {
        return build::input_hash(input.input, error) == input.value;
    };
    CHECK(current(direct->front()));
    CHECK(current(recursive->front()));
    write(directory / "firat.bin", "67");
    write(directory / ".cache/edirne.yugo", "\n");
    CHECK(current(recursive->front()));
    std::filesystem::create_directory(directory / "avlu");
    CHECK(current(direct->front()));
    CHECK_FALSE(current(recursive->front()));
    auto with_child = record(2, ",\"children\":[\"avlu\"]");
    REQUIRE(with_child);
    CHECK(current(with_child->front()));
    write(directory / "oda.test.yugo", "\n");
    CHECK_FALSE(current(with_child->front()));
    CHECK_FALSE(record(1, ",\"children\":[]"));
    CHECK_FALSE(record(2, ",\"children\":[67]"));
    CHECK_FALSE(record(3, ""));
}
