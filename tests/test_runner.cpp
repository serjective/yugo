#include "yugo/test_runner.h"
#include "concurrency_support.h"
#include "yugo/interpreter.h"
#include "yugo/json.h"
#include "yugo/system_host.h"
#include <atomic>
#include <catch2/catch_test_macros.hpp>
#include <chrono>
#include <fstream>
#include <regex>
#include <thread>

using namespace yugo;

TEST_CASE("concurrent subprocesses do not inherit each other's pipes", "[test-runner]") {
    // A long-lived child must not hold the output pipes of children spawned beside it.
    std::thread sleeper([] { run_process({"/bin/sleep", "2"}, 10); });
    std::atomic<long long> slowest{0};
    std::atomic<int> wrong{0};
    std::vector<std::thread> workers;
    for (int w = 0; w < 7; ++w) {
        workers.emplace_back([&] {
            for (int i = 0; i < 20; ++i) {
                auto start = std::chrono::steady_clock::now();
                auto run = run_process({"/bin/echo", "kotor"}, 10);
                auto elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(
                                   std::chrono::steady_clock::now() - start)
                                   .count();
                long long previous = slowest.load();
                while (elapsed > previous && !slowest.compare_exchange_weak(previous, elapsed)) {
                }
                // Catch2 assertions are not thread-safe: count here, check below.
                wrong += !run.ok() || run.out != "kotor\n";
            }
        });
    }
    for (auto& worker : workers) {
        worker.join();
    }
    sleeper.join();
    CHECK(wrong.load() == 0);
    CHECK(slowest.load() < 1000);
}

TEST_CASE("interpreter entries can skip verification and report budgets", "[test-runner]") {
    auto c = concurrency_test::compile(
        "func spin() -> Int { var n = 0; while n >= 0 { n += 1 }; return n }\n"
        "func main() -> Int { return 67 }");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    mir::InterpretOptions options;
    options.verified = true;
    auto run = mir::interpret(c->module, options);
    CHECK(run.ok());
    CHECK(run.result == 67);
    CHECK_FALSE(run.resource_limit);
    mir::FunctionId spin;
    for (uint32_t i = 1; i < c->module.functions.size(); ++i) {
        if (c->module.functions[i].name == "Main.spin") {
            spin = mir::FunctionId{i};
        }
    }
    REQUIRE(spin);
    options.entry = spin;
    options.steps = 10000;
    run = mir::interpret(c->module, options);
    CHECK_FALSE(run.ok());
    CHECK(run.error == "interpreter step limit exceeded");
    CHECK(run.resource_limit);
}

namespace {
using Codes = std::vector<std::pair<std::string, std::string>>;
Codes test_errors(const std::string& source) {
    auto c = concurrency_test::compile(source);
    Codes result;
    for (const auto& d : c->diagnostics.all()) {
        if (d.severity == Severity::Error) {
            result.push_back({d.code, std::string(c->sources.text(d.span))});
        }
    }
    return result;
}
}

TEST_CASE("test declarations are validated in every build", "[test-runner][diagnostics]") {
    auto check = [](const std::string& declaration, Codes expected) {
        INFO(declaration);
        CHECK(test_errors(declaration + "\nfunc main() -> Int { return 67 }") == expected);
    };
    check("struct Sanduk { @test func m() {} }", {{"E0246", "test"}});
    check("struct Pjesma { @test static func s() {} }", {{"E0246", "test"}});
    check("@test @test func dvaput() {}", {{"E0246", "test"}});
    check("@test(\"x\") func bez() {}", {{"E0246", "\"x\""}});
    check("@test(trap: \"x\") func pogresno() {}", {{"E0246", "trap"}});
    check("@test(skip: \"a\", skip: \"b\") func dvakrat() {}", {{"E0246", "skip: \"b\""}});
    check("@test(traps: 3) func broj() {}", {{"E0246", "3"}});
    check("@test(skip: \"\") func prazan() {}", {{"E0246", "\"\""}});
    check("@test func opci<T>() {}", {{"E0246", "T"}});
    check("@test func parametar(n: Int) {}", {{"E0246", "n"}});
    check("@test func vrati() -> Int { return 1 }", {{"E0246", "Int"}});
    check("@test unsafe func opasno() {}", {{"E0246", "opasno"}});
    check("@test struct Tip {}", {{"E0102", "test"}});
    check("attribute test(n: Int)", {{"E0356", "attribute test(n: Int)"}});
    auto c = concurrency_test::compile("@test(trap: \"x\") func pogresno() {}\n"
                                       "func main() -> Int { return 67 }");
    REQUIRE(c->diagnostics.all().size() == 1);
    const auto& unknown = c->diagnostics.all().front();
    REQUIRE(unknown.fixes.size() == 1);
    CHECK(unknown.fixes[0].replacement == "traps");
    CHECK(unknown.fixes[0].machine_applicable);
    REQUIRE(unknown.labels.size() == 1);
    CHECK(c->sources.text(unknown.labels[0].span) == "test");
}

TEST_CASE("root-module tests are registered and stay ordinary functions", "[test-runner]") {
    CompileOptions options;
    options.load_module = [](std::string_view name) -> ModuleLoadResult {
        if (name == "Biblioteka") {
            return {{{"Biblioteka/b.yugo", "@test public func uvezen() {}\n"}}, {}};
        }
        return concurrency_test::library(name);
    };
    auto c = compile_for_host({{"testovi.yugo", R"(import Biblioteka
enum Greska { case prazno }
@test func sabira() { assert(60 + 7 == 67) }
@test func vraca() -> Result<(), Greska> { return .ok(()) }
@test(traps: "out of bounds") func granice() { let a = [1, 2]; let i = 2; print(a[i]) }
@test(skip: "spor") func sporo() {}
func main() -> Int { return 67 }
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    const auto& tests = c->semantics.tests;
    REQUIRE(tests.size() == 5);
    std::vector<std::string> registered;
    for (const auto& test : tests) {
        if (test.registered) {
            registered.push_back(test.name);
        }
    }
    CHECK(registered ==
          std::vector<std::string>{"Main.sabira", "Main.vraca", "Main.granice", "Main.sporo"});
    CHECK(tests[1].returns_result);
    CHECK(tests[2].traps == "out of bounds");
    CHECK(tests[3].skip == "spor");
    bool lowered = false;
    for (const auto& function : c->module.functions) {
        lowered |= function.name == "Main.granice";
    }
    CHECK(lowered);
    CHECK(mir::interpret(c->module).result == 67);
}

namespace {
const char* const testovi = R"(import core
import io
struct Greska: core.Format {
    let kod: Int
    func format(_ sink: inout any core.Sink) -> Result<(), core.FormatError> {
        let text: StaticString = "greska 67"
        return text.format(&sink)
    }
}
var brojac: Int = 0
@test func sabira() { assert(60 + 7 == 67) }
@test func vraca() -> Result<(), Greska> { return .ok(()) }
@test func pada() -> Result<(), Greska> { return .err(Greska(kod: 67)) }
@test(traps: "out of bounds") func granice() { let a = [1, 2]; let i = 2; print(a[i]) }
@test(skip: "spor") func sporo() {}
@test func izolacija() { unsafe { brojac += 1; assert(brojac == 1) } }
@test func izolacija2() { unsafe { brojac += 1; assert(brojac == 1) } }
func main() -> Int { return 1 }
)";
std::unique_ptr<Compilation> test_build(const std::string& source) {
    CompileOptions options;
    options.load_module = concurrency_test::library;
    options.test = true;
    return compile_for_host({{"testovi.yugo", source}}, options);
}
mir::Interpretation run_entry(const Compilation& c, mir::FunctionId entry,
                              std::vector<std::string> environment = {}) {
    mir::VirtualSystemOptions system_options;
    system_options.arguments = {"testovi"};
    system_options.environment = std::move(environment);
    mir::VirtualSystem system(std::move(system_options));
    mir::InterpretOptions options;
    options.entry = entry;
    options.steps = 50000000;
    options.system = &system;
    return mir::interpret(c.module, options);
}
}

TEST_CASE("test builds list the root module's tests and generate a dispatcher", "[test-runner]") {
    auto c = test_build(testovi);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    const auto& tests = c->module.tests;
    REQUIRE(tests.size() == 7);
    CHECK(tests[0].name == "Main.sabira");
    CHECK(tests[2].reports_result);
    CHECK(tests[3].traps == "out of bounds");
    CHECK(tests[4].skip == "spor");
    auto dump = mir::dump(c->module);
    CHECK(dump.find("test 3 \"Main.granice\" @") != std::string::npos);
    CHECK(dump.find("traps=\"out of bounds\"") != std::string::npos);
    CHECK(c->module.functions[c->module.main.value].name == "Main.main$tests");
    CHECK(run_entry(*c, tests[0].entry).result == 0);
    CHECK(run_entry(*c, tests[1].entry).result == 0);
    auto failed = run_entry(*c, tests[2].entry);
    CHECK(failed.ok());
    CHECK(failed.result == 102);
    CHECK(failed.output == "greska 67\n");
    auto trapped = run_entry(*c, tests[3].entry);
    CHECK_FALSE(trapped.ok());
    CHECK(trapped.error.find("out of bounds") != std::string::npos);
    CHECK(run_entry(*c, tests[5].entry).ok());
    CHECK(run_entry(*c, tests[6].entry).ok());
    CHECK(run_entry(*c, {}, {"YUGO_TEST_INDEX=2"}).result == 102);
    CHECK(run_entry(*c, {}, {"HOME=/tmp", "YUGO_TEST_INDEX=1"}).result == 0);
    auto missing = run_entry(*c, {});
    CHECK_FALSE(missing.ok());
    CHECK(missing.error.find("run test binaries through yugoc --test") != std::string::npos);
    auto normal = concurrency_test::compile(testovi);
    REQUIRE(normal->ok());
    CHECK(normal->module.tests.empty());
    CHECK(mir::interpret(normal->module).result == 1);
}

TEST_CASE("malformed test tables are rejected", "[test-runner][mir]") {
    auto c = test_build(testovi);
    REQUIRE(c->ok());
    auto rejected = [&](auto change) {
        auto module = c->module;
        change(module);
        Diagnostics diagnostics;
        return !mir::verify(module, diagnostics);
    };
    CHECK(rejected([](mir::Module& m) { m.tests[0].entry = {}; }));
    CHECK(rejected([](mir::Module& m) { m.tests[0].entry = m.initializer; }));
    CHECK(rejected([](mir::Module& m) { m.tests[0].reports_result = true; }));
    CHECK(rejected([](mir::Module& m) { m.tests[2].reports_result = false; }));
    CHECK(rejected([](mir::Module& m) { m.tests[1].name = m.tests[0].name; }));
    CHECK(rejected([](mir::Module& m) { m.tests[1].name.clear(); }));
    CHECK(rejected([](mir::Module& m) {
        m.tests[0].entry = mir::FunctionId{static_cast<uint32_t>(m.functions.size())};
    }));
    CHECK_FALSE(rejected([](mir::Module&) {}));
}

namespace {
const char* const ishodi = R"yugo(import core
import system
struct Greska: core.Format {
    let kod: Int
    func format(_ sink: inout any core.Sink) -> Result<(), core.FormatError> {
        let text: StaticString = "greska 67"
        return text.format(&sink)
    }
}
struct Halka {
    let next: Kutu<Optional<Shared<Halka>>>
}
var brojac: Int = 0
func dubina(_ n: Int) -> Int { return dubina(n + 1) + 1 }
@test func prolazi() { assert(60 + 7 == 67) }
@test func tvrdnja() { print(1); assert(60 + 6 == 67) }
@test func greska() -> Result<(), Greska> { return .err(Greska(kod: 67)) }
@test func uspjeh() -> Result<(), Greska> { return .ok(()) }
@test(traps: "out of bounds") func ocekivana() { let a = [1, 2]; let i = 2; print(a[i]) }
@test(traps: "division by zero") func druga() { let a = [1, 2]; let i = 2; print(a[i]) }
@test(traps: "out of bounds") func bezZamke() {}
@test(skip: "spor") func preskocena() { assert(false) }
@test func izlaz() { system.Process.exit(3) }
@test func cistIzlaz() { system.Process.exit(0) }
@test func izolacija() { unsafe { brojac += 1; assert(brojac == 1) } }
@test func izolacija2() { unsafe { brojac += 1; assert(brojac == 1) } }
@test func curi() {
    let arch = core.shared(Halka(next: core.kutu<Optional<Shared<Halka>>>(.none)))
    let writer = core.write_kutu(arch.pointee.next)
    writer.pointee = .some(arch)
    drop(writer)
}
)yugo";
std::map<std::string, std::pair<TestOutcome, std::string>> outcomes(const TestRun& run) {
    std::map<std::string, std::pair<TestOutcome, std::string>> result;
    for (const auto& test : run.results) {
        result[test.name] = {test.outcome, test.failure ? test.failure->code : ""};
    }
    return result;
}
void check_outcomes(const TestRun& run) {
    auto seen = outcomes(run);
    using O = TestOutcome;
    CHECK(seen["Main.prolazi"] == std::pair{O::Passed, std::string()});
    CHECK(seen["Main.tvrdnja"] == std::pair{O::Failed, std::string("R0001")});
    CHECK(seen["Main.greska"] == std::pair{O::Failed, std::string("R0004")});
    CHECK(seen["Main.uspjeh"] == std::pair{O::Passed, std::string()});
    CHECK(seen["Main.ocekivana"] == std::pair{O::Passed, std::string()});
    CHECK(seen["Main.druga"] == std::pair{O::Failed, std::string("R0005")});
    CHECK(seen["Main.bezZamke"] == std::pair{O::Failed, std::string("R0005")});
    CHECK(seen["Main.preskocena"] == std::pair{O::Skipped, std::string()});
    CHECK(seen["Main.izlaz"] == std::pair{O::Failed, std::string("R0001")});
    CHECK(seen["Main.cistIzlaz"] == std::pair{O::Passed, std::string()});
    CHECK(seen["Main.izolacija"] == std::pair{O::Passed, std::string()});
    CHECK(seen["Main.izolacija2"] == std::pair{O::Passed, std::string()});
    CHECK(seen["Main.curi"].first == O::Passed);
    for (const auto& test : run.results) {
        if (test.name == "Main.greska") {
            REQUIRE(test.failure);
            CHECK(test.failure->message == "the test returned .err: greska 67");
        }
        if (test.name == "Main.tvrdnja") {
            REQUIRE(test.failure);
            CHECK(test.failure->message == "assertion failed: 60 + 6 == 67 (left: 66, right: 67)");
            CHECK((test.out + test.err).find("1\n") != std::string::npos);
        }
    }
    CHECK_FALSE(run.ok());
}
}

TEST_CASE("the interpreter runs each test in isolation and classifies its end", "[test-runner]") {
    auto c = test_build(ishodi);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    TestRunOptions options;
    options.mode = TestMode::Interpreter;
    for (unsigned jobs : {1u, 4u}) {
        options.jobs = jobs;
        auto run = run_tests(*c, options);
        REQUIRE(run);
        check_outcomes(*run);
        for (const auto& test : run->results) {
            if (test.name == "Main.curi") {
                REQUIRE(test.warning);
                CHECK(test.warning->code == "R0008");
                CHECK(test.warning->message == "2 owners were never released");
            } else {
                CHECK_FALSE(test.warning);
            }
        }
    }
    options.fail_on_leaks = true;
    options.filters = {"curi"};
    auto leaking = run_tests(*c, options);
    REQUIRE(leaking);
    REQUIRE(leaking->results.size() == 1);
    CHECK(leaking->results[0].outcome == TestOutcome::Failed);
    CHECK(leaking->filtered_out == 12);
    auto limited = test_build("@test(traps: \"step limit\") func vrti() { var n = 0; "
                              "while n >= 0 { n += 1 } }");
    REQUIRE(limited->ok());
    TestRunOptions few;
    few.mode = TestMode::Interpreter;
    few.steps = 1000;
    auto spun = run_tests(*limited, few);
    REQUIRE(spun);
    REQUIRE(spun->results.size() == 1);
    CHECK(spun->results[0].outcome == TestOutcome::Failed);
    REQUIRE(spun->results[0].failure);
    CHECK(spun->results[0].failure->notes ==
          std::vector<std::string>{"raise the budget with --test-steps"});
    TestRunOptions exact;
    exact.filters = {"izolacija"};
    CHECK(select_tests(c->module, exact).size() == 2);
    exact.exact = true;
    exact.filters = {"Main.izolacija"};
    CHECK(select_tests(c->module, exact).size() == 1);
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("native tests run as separate processes in every profile", "[test-runner][native]") {
    for (auto profile : {Profile::Debug, Profile::Release}) {
        CompileOptions compile;
        compile.load_module = concurrency_test::library;
        compile.test = true;
        compile.profile = profile;
        auto c = compile_for_host({{"ishodi.yugo", ishodi}}, compile);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        for (unsigned optimization : {0u, 2u}) {
            TestRunOptions options;
            options.build.backend.optimization = optimization;
            options.build.backend.debug_info = DebugInfoLevel::Lines;
            options.build.runtime = YUGO_TEST_RUNTIME;
            for (unsigned jobs : {1u, 4u}) {
                options.jobs = jobs;
                auto run = run_tests(*c, options);
                INFO(c->diagnostics.render_text(c->sources));
                REQUIRE(run);
                check_outcomes(*run);
            }
        }
    }
}

TEST_CASE("native test deadlines, crashes and output limits fail only their test",
          "[test-runner][native]") {
    auto c = test_build(R"yugo(func dubina(_ n: Int) -> Int { return dubina(n + 1) + 1 }
@test func vrti() { var n = 0; while n >= 0 { n = n % 1000 + 1 } }
@test func stog() { print(dubina(0)) }
@test func brbljiv() { var i = 0; while i < 100000 { print(67); i += 1 } }
@test func prolazi() { assert(true) }
)yugo");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    TestRunOptions options;
    options.build.runtime = YUGO_TEST_RUNTIME;
    options.timeout_seconds = 1;
    options.output_limit = 4096;
    auto run = run_tests(*c, options);
    REQUIRE(run);
    auto seen = outcomes(*run);
    CHECK(seen["Main.vrti"] == std::pair{TestOutcome::Failed, std::string("E0302")});
    CHECK(seen["Main.stog"].first == TestOutcome::Failed);
    CHECK(seen["Main.brbljiv"] == std::pair{TestOutcome::Failed, std::string("E0306")});
    CHECK(seen["Main.prolazi"] == std::pair{TestOutcome::Passed, std::string()});
}

TEST_CASE("test binaries need the runner", "[test-runner][native]") {
    CompileOptions compile;
    compile.load_module = concurrency_test::library;
    compile.test = true;
    auto c = compile_for_host({{"edirne.yugo", "@test func prolazi() { assert(true) }\n"
                                               "@test func pada() { assert(false) }\n"}},
                              compile);
    REQUIRE(c->ok());
    TestRunOptions options;
    options.build.runtime = YUGO_TEST_RUNTIME;
    auto run = run_tests(*c, options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(run);
    auto seen = outcomes(*run);
    CHECK(seen["Main.prolazi"].first == TestOutcome::Passed);
    CHECK(seen["Main.pada"].first == TestOutcome::Failed);
    TempDirectory directory;
    BuildOptions build;
    build.output = directory.path() / "edirne";
    build.runtime = options.build.runtime;
    REQUIRE(build_executable(*c, build).success);
    auto direct = run_process({build.output.string()}, 30);
    CHECK(direct.exit_code == 101);
    CHECK(direct.err.find("run test binaries through yugoc --test") != std::string::npos);
}
#endif

TEST_CASE("yugoc --test reports text, JSON lines and exit statuses", "[test-runner]") {
    TempDirectory directory;
    auto write = [&](const std::string& name, const std::string& text) {
        auto path = directory.path() / name;
        std::ofstream(path) << text;
        return path.string();
    };
    auto good = write("dobro.yugo", "@test func sabira() { assert(60 + 7 == 67) }\n"
                                    "@test(skip: \"spor\") func sporo() {}\n");
    auto bad = write("lose.yugo", "@test func sabira() { assert(60 + 7 == 67) }\n"
                                  "@test func pada() { assert(60 + 6 == 67) }\n");
    EnvironmentOverrides environment{{"YUGO_SOURCE_STDLIB", YUGO_TEST_STDLIB}};
    auto yugoc = [&](std::vector<std::string> arguments) {
        arguments.insert(arguments.begin(), YUGO_TEST_COMPILER);
        return run_process(arguments, 120, 16 << 20, environment);
    };
    auto normalized = [](std::string text) {
        return std::regex_replace(text, std::regex(R"(\(\d+(\.\d+)? m?s\))"), "(T)");
    };
    auto passing = yugoc({"--test", "--interpret", good});
    CHECK(passing.exit_code == 0);
    CHECK(normalized(passing.out) == "running 2 tests\n"
                                     "test Main.sabira ... ok (T)\n"
                                     "test Main.sporo  ... skipped (spor)\n"
                                     "\ntest result: ok. 1 passed; 0 failed; 1 skipped; "
                                     "0 filtered out (T)\n");
    auto failing = yugoc({"--test", "--interpret", bad});
    CHECK(failing.exit_code == 101);
    CHECK(failing.out.find("test Main.pada   ... FAILED") != std::string::npos);
    CHECK(failing.out.find("error[R0001]: assertion failed: 60 + 6 == 67") != std::string::npos);
    auto listed = yugoc({"--test", "--list", good});
    CHECK(listed.exit_code == 0);
    CHECK(listed.out == "Main.sabira\nMain.sporo (skipped: spor)\n");
    auto json_run = yugoc({"--test", "--interpret", "--diagnostics=json", bad});
    CHECK(json_run.exit_code == 101);
    std::vector<std::string> types;
    std::istringstream lines(json_run.out);
    for (std::string line; std::getline(lines, line);) {
        auto parsed = json::parse(line);
        REQUIRE(parsed.value);
        auto event = &*parsed.value;
        types.push_back(std::string(*event->string_field("type")));
        if (types.back() == "result" && *event->string_field("name") == "Main.pada") {
            CHECK(*event->string_field("outcome") == "failed");
            REQUIRE(event->find("failure"));
        }
    }
    CHECK(types == std::vector<std::string>{"plan", "result", "result", "summary"});
    CHECK(yugoc({"--filter", "x", good}).exit_code == 1);
    CHECK(yugoc({"--test", "--run", good}).exit_code == 1);
    CHECK(yugoc({"--test", "--interpret", "--test-timeout", "5", good}).exit_code == 1);
}

#if defined(__APPLE__) && defined(YUGO_HAS_LLVM)
TEST_CASE("signed native test binaries reach entitlement-gated APIs", "[test-runner]") {
    if (run_process({"/usr/sbin/sysctl", "-n", "kern.hv_support"}, 10).out != "1\n") {
        SKIP("Hypervisor.framework is not available on this host");
    }
    TempDirectory directory;
    auto write = [&](const std::string& name, const std::string& text) {
        auto path = directory.path() / name;
        std::ofstream(path) << text;
        return path.string();
    };
    auto entitlements =
        write("izmir.entitlements",
              "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n"
              "<!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" "
              "\"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">\n"
              "<plist version=\"1.0\"><dict><key>com.apple.security.hypervisor</key><true/>"
              "</dict></plist>\n");
    // hv_vm_create takes an optional configuration object; a pointer-width zero is NULL.
    // It returns HV_DENIED (not 0) to a process without the hypervisor entitlement.
    auto source =
        write("izmir.yugo", "@extern(\"C\") unsafe func hv_vm_create(_ config: UInt) -> i32\n"
                            "@extern(\"C\") unsafe func hv_vm_destroy() -> i32\n"
                            "@test func izmir_hypervisor() {\n"
                            "    unsafe {\n"
                            "        assert(hv_vm_create(0) == 0)\n"
                            "        assert(hv_vm_destroy() == 0)\n"
                            "    }\n"
                            "}\n");
    EnvironmentOverrides environment{{"YUGO_SOURCE_STDLIB", YUGO_TEST_STDLIB}};
    auto yugoc = [&](std::vector<std::string> arguments) {
        arguments.insert(arguments.begin(), YUGO_TEST_COMPILER);
        return run_process(arguments, 180, 16 << 20, environment);
    };
    std::vector<std::string> framework{"--link-object", "-framework", "--link-object",
                                       "Hypervisor"};
    auto with = [&](std::vector<std::string> extra) {
        std::vector<std::string> arguments{"--test"};
        arguments.insert(arguments.end(), framework.begin(), framework.end());
        arguments.insert(arguments.end(), extra.begin(), extra.end());
        arguments.push_back(source);
        return yugoc(arguments);
    };
    auto signed_run = with({"--test-entitlements", entitlements});
    INFO(signed_run.out + signed_run.err);
    CHECK(signed_run.exit_code == 0);
    CHECK(signed_run.out.find("test Main.izmir_hypervisor ... ok") != std::string::npos);
    auto unsigned_run = with({});
    CHECK(unsigned_run.exit_code == 101);
    auto missing = with({"--test-entitlements", (directory.path() / "ankara.plist").string()});
    CHECK(missing.exit_code == 1);
    CHECK(missing.err.find("E0002") != std::string::npos);
    CHECK(missing.err.find("cannot read test entitlements") != std::string::npos);
    auto interpreted =
        yugoc({"--test", "--interpret", "--test-entitlements", entitlements, source});
    CHECK(interpreted.exit_code == 1);
    CHECK(interpreted.err.find("--interpret builds none") != std::string::npos);
    auto without_test = yugoc({"--test-entitlements", entitlements, source});
    CHECK(without_test.exit_code == 1);
    CHECK(without_test.err.find("--test-entitlements") != std::string::npos);
}
#endif

namespace {
std::string pomocnici() {
    std::string dugo(1200, 'a');
    return R"yugo(import builtin
import core
import test
struct Tacka: core.Equatable, core.Format { let x: Int; let y: Int }
noncopyable struct Jedinstvena { let kod: Int }
@test func razlicite() { test.expect_equal(Tacka(x: 6, y: 7), Tacka(x: 60, y: 7)) }
@test func iste() { test.expect_not_equal(67, 67) }
@test func neuspjeh() { test.fail("Mostar je daleko") }
@test func bajtovi() { let poruka: StaticString = "Ohrid"; builtin.trap_bytes(core.string_bytes(poruka)) }
@test func jedinstvena() -> Result<(), Jedinstvena> { return .err(Jedinstvena(kod: 67)) }
@test func dugacka() { let a: StaticString = ")yugo" +
           dugo + R"yugo("; test.expect_equal(a, "b") }
@test func jednake() { test.expect_equal(Tacka(x: 6, y: 7), Tacka(x: 6, y: 7)) }
@test func nema() { let ohrid: Int? = .none; let _ = test.expect_some(ohrid) }
@test func pogresno() { let r: Result<Int, Int> = .err(67); let _ = test.expect_ok(r) }
)yugo";
}
void check_helpers(const Compilation& c, const TestRun& run) {
    std::map<std::string, const TestResult*> by_name;
    for (const auto& test : run.results) {
        by_name[test.name] = &test;
    }
    auto failure = [&](const std::string& name) -> const Diagnostic& {
        INFO(name);
        REQUIRE(by_name[name]);
        REQUIRE(by_name[name]->failure);
        return *by_name[name]->failure;
    };
    const auto& unequal = failure("Main.razlicite");
    CHECK(unequal.message ==
          "expect_equal failed: left Tacka(x: 6, y: 7), right Tacka(x: 60, y: 7)");
    auto at = c.sources.position(unequal.span);
    CHECK(at.line == 6);
    CHECK(at.column == 26);
    CHECK(failure("Main.iste").message == "expect_not_equal failed: both are 67");
    CHECK(failure("Main.neuspjeh").message == "Mostar je daleko");
    CHECK(c.sources.position(failure("Main.neuspjeh").span).line == 8);
    CHECK(failure("Main.bajtovi").message == "Ohrid");
    CHECK(failure("Main.jedinstvena").message ==
          "the test returned .err: a value of type Jedinstvena");
    const auto& long_message = failure("Main.dugacka").message;
    CHECK(long_message.size() == 1024);
    CHECK(long_message.ends_with("..."));
    CHECK(by_name["Main.jednake"]->outcome == TestOutcome::Passed);
    CHECK(failure("Main.nema").message == "expect_some failed: the value is .none");
    CHECK(c.sources.position(failure("Main.nema").span).line == 13);
    CHECK(failure("Main.pogresno").message == "expect_ok failed: the result is .err(67)");
    CHECK(c.sources.position(failure("Main.pogresno").span).line == 14);
}
}

TEST_CASE("test assertions report formatted values at the caller", "[test-runner]") {
    auto c = test_build(pomocnici());
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    TestRunOptions options;
    options.mode = TestMode::Interpreter;
    auto run = run_tests(*c, options);
    REQUIRE(run);
    check_helpers(*c, *run);
#ifdef YUGO_HAS_LLVM
    for (unsigned optimization : {0u, 2u}) {
        TestRunOptions native;
        native.build.backend.optimization = optimization;
        native.build.backend.debug_info = DebugInfoLevel::Lines;
        native.build.runtime = YUGO_TEST_RUNTIME;
        auto native_run = run_tests(*c, native);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(native_run);
        check_helpers(*c, *native_run);
    }
#endif
}

TEST_CASE("each test has a scratch directory and deterministic interpreter hash seeds",
          "[test-runner]") {
    auto c = test_build(R"yugo(import core
import io
import test
@test func putanja() { io.print_line(test.scratch_path("vardar.txt")) }
@test func sjeme() {
    var mapa = core.hash_map<Int, Int>(capacity: 0)
    for i in 1..<12 { let _ = mapa.insert(i * 67, i) }
    for unos in borrow mapa { print(unos.pointee.1) }
}
)yugo");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    TestRunOptions options;
    options.mode = TestMode::Interpreter;
    auto first = run_tests(*c, options);
    auto second = run_tests(*c, options);
    REQUIRE(first);
    REQUIRE(second);
    REQUIRE(first->ok());
    CHECK(first->results[0].out == "/yugo-test/vardar.txt\n");
    CHECK(first->results[1].out == second->results[1].out);
#ifdef YUGO_HAS_LLVM
    TestRunOptions native;
    native.build.runtime = YUGO_TEST_RUNTIME;
    auto run = run_tests(*c, native);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(run);
    REQUIRE(run->ok());
    std::string path = run->results[0].out;
    REQUIRE(path.ends_with("/test-0/vardar.txt\n"));
    path.resize(path.size() - std::string("/vardar.txt\n").size());
    CHECK_FALSE(std::filesystem::exists(path));
#endif
}

TEST_CASE("dynamic trap messages are read-only byte spans", "[test-runner][mir]") {
    auto c = test_build(pomocnici());
    REQUIRE(c->ok());
    mir::FunctionId owner;
    size_t block = 0, index = 0;
    for (uint32_t f = 1; f < c->module.functions.size() && !owner; ++f) {
        const auto& function = c->module.functions[f];
        for (size_t b = 0; b < function.blocks.size() && !owner; ++b) {
            for (size_t i = 0; i < function.blocks[b].instructions.size(); ++i) {
                const auto& in = function.blocks[b].instructions[i];
                if (in.op == mir::Op::Trap &&
                    c->module.types[function.locals[in.operands[0].value].type].kind ==
                        mir::TypeKind::Span) {
                    owner = mir::FunctionId{f};
                    block = b;
                    index = i;
                    break;
                }
            }
        }
    }
    REQUIRE(owner);
    auto rejected = [&](mir::TypeId type) {
        auto module = c->module;
        auto& function = module.functions[owner.value];
        auto message = function.blocks[block].instructions[index].operands[0];
        function.locals[message.value].type = type;
        Diagnostics diagnostics;
        return !mir::verify(module, diagnostics);
    };
    auto& types = c->module.types;
    CHECK(rejected(types.span(mir::builtin(mir::Builtin::U8), true)));
    CHECK(rejected(types.span(mir::builtin(mir::Builtin::I64), false)));
    CHECK(rejected(mir::builtin(mir::Builtin::I64)));
}

TEST_CASE("the dispatcher scales past one switch of tests", "[test-runner]") {
    std::string source = "func zbir(_ a: Int, _ b: Int) -> Int { return a + b }\n";
    for (int i = 0; i < 150; ++i) {
        source += "@test func sabira" + std::to_string(i) + "() { assert(zbir(" +
                  std::to_string(i) + ", 67) == " + std::to_string(i + 67) + ") }\n";
    }
    source += "@test func pada() { assert(zbir(1, 1) == 67) }\n";
    auto c = test_build(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    REQUIRE(c->module.tests.size() == 151);
    for (int index : {0, 63, 64, 127, 149}) {
        CHECK(run_entry(*c, {}, {"YUGO_TEST_INDEX=" + std::to_string(index)}).result == 0);
    }
    auto last = run_entry(*c, {}, {"YUGO_TEST_INDEX=150"});
    CHECK(last.error.find("assertion failed: zbir(1, 1) == 67") != std::string::npos);
    auto beyond = run_entry(*c, {}, {"YUGO_TEST_INDEX=151"});
    CHECK(beyond.error.find("run test binaries through yugoc --test") != std::string::npos);
    TestRunOptions options;
    options.mode = TestMode::Interpreter;
    auto run = run_tests(*c, options);
    REQUIRE(run);
    CHECK(run->results.size() == 151);
    CHECK(outcomes(*run)["Main.pada"].first == TestOutcome::Failed);
    CHECK(outcomes(*run)["Main.sabira149"].first == TestOutcome::Passed);
}
