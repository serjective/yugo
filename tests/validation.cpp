#include "project_support.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include "yugo/system_host.h"
#include <algorithm>
#include <atomic>
#include <catch2/catch_test_macros.hpp>
#include <cstdlib>
#include <filesystem>
#include <regex>
#include <set>
#include <sstream>
#include <thread>
#include <utility>

using namespace yugo;
namespace {
using Strings = std::vector<std::string>;
const std::filesystem::path repository = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
const bool subprocess_default = [] {
    setenv("YUGO_VALIDATION_CACHE", "off", 0);
    setenv("YUGO_INCREMENTAL", "off", 0);
    return true;
}();

struct Ledger final : ModuleValidation {
    std::set<std::string> keys;
    size_t records = 0;
    bool validated(std::string_view key) override {
        return keys.contains(std::string(key));
    }
    void record(std::string_view key) override {
        keys.emplace(key);
        ++records;
    }
};
using Modules = std::map<std::string, std::vector<SourceInput>>;
CompileOptions options_with(std::shared_ptr<ModuleValidation> ledger, Modules extra = {}) {
    CompileOptions options;
    options.validation = std::move(ledger);
    options.load_module = [extra = std::move(extra)](std::string_view module) {
        if (auto found = extra.find(std::string(module)); found != extra.end()) {
            return ModuleLoadResult{found->second, {}};
        }
        return discover_module(module, {repository / "examples/lib"}, "");
    };
    return options;
}
Strings rendered(const Compilation& c) {
    Strings result;
    for (const auto& d : c.diagnostics.all()) {
        std::string text = d.code + "@" + c.sources.file(d.span.file).name + ":" +
                           std::to_string(d.span.begin) + "-" + std::to_string(d.span.end) + " " +
                           d.message;
        for (const auto& label : d.labels) {
            text += " | " + std::to_string(label.span.file.value) + ":" +
                    std::to_string(label.span.begin) + " " + label.message;
        }
        for (const auto& note : d.notes) {
            text += " | " + note;
        }
        result.push_back(std::move(text));
    }
    return result;
}
std::string identity(const Compilation& c) {
    return c.ok() ? mir::module_identity(c.module) : std::string();
}
std::string key_of(const Compilation& c, std::string_view module) {
    for (size_t m = 1; m < c.source_modules.size(); ++m) {
        if (c.source_modules[m].name == module) {
            return c.module_keys.at(m);
        }
    }
    return "absent";
}
size_t check_equivalence(const std::vector<SourceInput>& inputs, CompileOptions options) {
    auto ledger = std::exchange(options.validation, {});
    auto off = compile(inputs, options);
    options.validation = std::move(ledger);
    auto cold = compile(inputs, options);
    auto warm = compile(inputs, options);
    options.lowering = LoweringScope::Analyzed;
    auto checked = compile(inputs, options);
    INFO(off->diagnostics.render_text(off->sources));
    CHECK(rendered(*cold) == rendered(*off));
    CHECK(rendered(*warm) == rendered(*off));
    CHECK(rendered(*checked) == rendered(*off));
    CHECK(warm->recovery_stopped == off->recovery_stopped);
    CHECK(identity(*cold) == identity(*off));
    CHECK(identity(*warm) == identity(*off));
    CHECK(warm->scope_statistics.recorded == 0);
    CHECK(warm->scope_statistics.analyzed <= cold->scope_statistics.analyzed);
    if (warm->ok()) {
        CHECK(warm->scope_statistics.borrow_checked <= cold->scope_statistics.borrow_checked);
        CHECK(warm->scope_statistics.borrow_functions == off->scope_statistics.borrow_functions);
        CHECK(off->scope_statistics.borrow_checked == off->scope_statistics.borrow_functions);
    }
    return warm->scope_statistics.functions - warm->scope_statistics.analyzed;
}
void check_borrow_scope(const Compilation& c) {
    auto scope = borrow_check_scope(c);
    if (scope.empty()) {
        return;
    }
    const auto& functions = c.module.functions;
    REQUIRE(scope.size() == functions.size());
    for (size_t f = 1; f < functions.size(); ++f) {
        const auto& function = functions[f];
        INFO(function.name);
        if (!scope[f]) {
            CHECK(function.unit_kind == cfg::UnitKind::Declaration);
            CHECK(c.trusted_modules.at(function.owner));
            CHECK_FALSE(function.coroutine);
            continue;
        }
        for (const auto& block : function.blocks) {
            for (const auto& instruction : block.instructions) {
                if (instruction.op == cfg::Op::Call) {
                    CHECK(scope.at(instruction.callee.value));
                }
            }
        }
    }
    CHECK(scope.at(c.module.main.value));
}
const std::string kervan = R"(
import core
import task
public func selam(_ n: Int) -> Int { return n + 60 }
public async func holder(_ lock: borrowing Mutex<Int>) -> Int {
    let held = core.lock_mutex(lock)
    await task.yield_now()
    return held.pointee
}
)";
}

TEST_CASE("validated modules keep the examples' diagnostics and MIR", "[validation]") {
    auto ledger = std::make_shared<Ledger>();
    size_t examples = 0, skipped = 0, borrow_skipped = 0;
    for (const auto& entry : std::filesystem::directory_iterator(repository / "examples")) {
        if (entry.path().extension() != ".yugo") {
            continue;
        }
        INFO(entry.path().string());
        std::string error;
        auto source = read_file(entry.path(), error);
        REQUIRE(source);
        auto options = options_with(ledger);
        skipped += check_equivalence({{entry.path().string(), *source}}, options);
        auto warm = compile({{entry.path().string(), *source}}, options);
        check_borrow_scope(*warm);
        borrow_skipped +=
            warm->scope_statistics.borrow_functions - warm->scope_statistics.borrow_checked;
        ++examples;
    }
    CHECK(examples > 20);
    CHECK(ledger->keys.size() >= 8);
    CHECK(skipped > 1000);
    CHECK(borrow_skipped > 1000);
}
TEST_CASE("validated synchronous modules can first reach async IO bodies",
          "[validation][async-io]") {
    auto ledger = std::make_shared<Ledger>();
    auto options = options_with(ledger);
    std::string failure;
    auto belgrade = read_file(repository / "tests/fixtures/stdlib_network.yugo", failure);
    auto ankara = read_file(repository / "tests/fixtures/stdlib_async_io.yugo", failure);
    REQUIRE(belgrade);
    REQUIRE(ankara);
    auto primed = compile({{"belgrade.yugo", *belgrade}}, options);
    INFO(primed->diagnostics.render_text(primed->sources));
    REQUIRE(primed->ok());
    for (int pass = 0; pass < 2; ++pass) {
        auto used = compile({{"ankara.yugo", *ankara}}, options);
        INFO(used->diagnostics.render_text(used->sources));
        CHECK(used->ok());
    }
}
TEST_CASE("a module compiled as the root is never trusted", "[validation]") {
    auto ledger = std::make_shared<Ledger>();
    auto defaults = options_with(ledger);
    defaults.load_resource = filesystem_resources({}, {repository / "stdlib"});
    for (const auto& entry : std::filesystem::directory_iterator(repository / "stdlib")) {
        if (!entry.is_directory()) {
            continue;
        }
        auto name = entry.path().filename().string();
        INFO(name);
        auto module = discover_module(name, {}, "");
        REQUIRE(module.error.empty());
        // Platform modules have no portable source file. Exercise each as a real root.
        auto options = defaults;
        if (name == "linux") {
            options.target.triple = "arm64-linux";
        } else if (name == "win32") {
            options.target.triple = "x86_64-windows";
        } else if (name == "darwin") {
            options.target.triple = "arm64-macos";
        }
        options.module_name = name;
        check_equivalence(module.files, options);
        auto unit = compile(module.files, options);
        INFO(unit->diagnostics.render_text(unit->sources));
        REQUIRE(unit->ok());
        CHECK_FALSE(unit->trusted_modules.at(1));
        CHECK(unit->module_keys.at(1).empty());
        const auto& roots = unit->source_modules.at(1).files;
        for (uint32_t i = 1; i < unit->semantics.functions.size(); ++i) {
            if (i >= unit->analysis_scope.size()) {
                CHECK(unit->semantics.functions[i].expansion_origin);
                continue;
            }
            auto syntax = unit->semantics.functions[i].syntax;
            if (syntax &&
                std::find(roots.begin(), roots.end(), unit->ast[syntax].span.file) != roots.end()) {
                CHECK(unit->analysis_scope[i]);
            }
        }
    }
}
TEST_CASE("validated modules keep move and borrow errors in the root", "[validation]") {
    auto ledger = std::make_shared<Ledger>();
    auto options = options_with(ledger);
    check_equivalence({{"warm.yugo", "import core\nfunc main() { print(core.buffer<Int>(capacity: "
                                     "1).count()) }\n"}},
                      options);
    const Strings cases = {
        "import core\nstruct Kasa { let x: Int\n deinit {} }\n"
        "func main() {\n    var belgrade = core.buffer<Int>(capacity: 4)\n"
        "    belgrade.append(67)\n    let k = Kasa(x: 67)\n    let a = consume k\n"
        "    let b = consume k\n}\n",
        "import core\nfunc sarajevo() -> ReadSpan<Int> {\n"
        "    let values = core.buffer<Int>(capacity: 4)\n    return values.span()\n}\n"
        "func main() { print(sarajevo().count) }\n",
        "import core\nfunc main() {\n    var kotor = core.buffer<Int>(capacity: 4)\n"
        "    kotor.append(67)\n    let span = kotor.span()\n    kotor.append(7)\n"
        "    print(span[0])\n}\n",
    };
    for (const auto& source : cases) {
        INFO(source);
        auto warm = compile({{"edirne.yugo", source}}, options);
        REQUIRE_FALSE(warm->ok());
        CHECK(warm->scope_statistics.trusted > 0);
        check_equivalence({{"edirne.yugo", source}}, options);
    }
}
TEST_CASE("validated imports register kernels reached through submitted closures",
          "[validation][gpu]") {
    auto ledger = std::make_shared<Ledger>();
    const auto trakia = R"(
import gpu
@kernel
func ankara(_ t: gpu.ThreadInfo, _ n: Int) {}
@kernel
func izmir(_ t: gpu.ThreadInfo, _ n: Int) {}
func sarajevo(_ batch: inout gpu.Batch, _ n: Int) {
    batch.run(izmir, grid: (1, 1, 1), group: (1, 1, 1), n)
    batch.run(izmir, grid: (1, 1, 1), group: (1, 1, 1), n)
}
public func mostar() -> Int {
    guard case .ok(let device) = gpu.Device.system() else { return 1 }
    let n = 67
    let work = device.submit { [n] batch in sarajevo(&batch, n) }
    if case .err(_) = gpu.wait(consume work) { return 1 }
    return 0
}
)";
    auto options = options_with(ledger, {{"trakia", {{"trakia.yugo", trakia}}}});
    options.lowering = LoweringScope::Analyzed;
    const std::vector<SourceInput> inputs{{"sofia.yugo", R"(
import gpu
import trakia
@kernel
func bursa(_ t: gpu.ThreadInfo, _ n: Int) {}
func main() -> Int { return trakia.mostar() }
)"}};
    auto cold = compile(inputs, options);
    INFO(cold->diagnostics.render_text(cold->sources));
    REQUIRE(cold->ok());
    REQUIRE(cold->module.entries.size() == 3);
    REQUIRE(ledger->keys.contains(key_of(*cold, "trakia")));

    auto warm = compile(inputs, options);
    INFO(warm->diagnostics.render_text(warm->sources));
    REQUIRE(warm->ok());
    // The root kernel has the same signature. Only the used import should join it.
    const auto& entries = warm->module.entries;
    REQUIRE(entries.size() == 2);
    CHECK(entries.front().name == "Main.bursa");
    size_t references = 0;
    for (const auto& function : warm->module.functions) {
        for (const auto& block : function.blocks) {
            for (const auto& instruction : block.instructions) {
                if (instruction.op == mir::Op::KernelReference) {
                    REQUIRE(instruction.integer < entries.size());
                    CHECK(entries[instruction.integer].name == "trakia.izmir");
                    ++references;
                }
            }
        }
    }
    CHECK(references == 2);
}
TEST_CASE("trusted modules still analyze coroutines and expansions", "[validation]") {
    auto ledger = std::make_shared<Ledger>();
    Modules extra{{"kervan", {{"kervan.yugo", kervan}}}};
    auto clean = "import core\nimport kervan\nfunc main() -> Int { return kervan.selam(7) }\n";
    auto options = options_with(ledger, extra);
    check_equivalence({{"ankara.yugo", clean}}, options);
    auto warm = compile({{"ankara.yugo", clean}}, options);
    REQUIRE(warm->ok());
    REQUIRE(warm->scope_statistics.trusted >= 3);
    for (uint32_t i = 1; i < warm->semantics.functions.size(); ++i) {
        const auto& function = warm->semantics.functions[i];
        INFO(function.qualified_name);
        if (i >= warm->analysis_scope.size()) {
            // Specializations created during lowering postdate the Collect scope.
            REQUIRE(function.expansion_origin);
            CHECK(function.body_checked);
        } else if (function.coroutine() || function.expansion_origin) {
            CHECK(warm->analysis_scope.at(i));
        }
    }
    check_borrow_scope(*warm);
    auto send = R"(
import core
import kervan
func requireSend<T: ?Owned & core.Future & Send>(_ value: T) {}
func main() {
    let lock = core.mutex(67)
    requireSend(kervan.holder(lock))
}
)";
    auto failed = compile({{"izmir.yugo", send}}, options);
    REQUIRE_FALSE(failed->ok());
    CHECK(failed->diagnostics.all().at(0).code == "E0250");
    check_equivalence({{"izmir.yugo", send}}, options);
}
TEST_CASE("trusted bodies skip the MIR borrow check unless untrusted code calls them",
          "[validation][borrowing]") {
    const std::string carsija = R"(
import core
public func halves(_ view: WriteSpan<Int>) -> (WriteSpan<Int>, WriteSpan<Int>) from view {
    let half = view.count / 2
    return core.split_write<Int>(consume view, at: half)
}
public func first(_ view: ReadSpan<Int>) -> Int { return view[0] }
public func bascarsija<T>(_ view: ReadSpan<T>) -> Int { return view.count }
)";
    auto ledger = std::make_shared<Ledger>();
    Modules extra{{"carsija", {{"carsija.yugo", carsija}}}};
    const std::string clean = R"(import core
import carsija
func main() -> Int {
    var values: [Int; 4] = [1, 2, 3, 4]
    let (low, high) = carsija.halves(core.write_span(&values))
    low[0] = 60
    high[0] = 7
    return low[0] + high[0]
}
)";
    auto options = options_with(ledger, extra);
    check_equivalence({{"sarajevo.yugo", clean}}, options);
    auto warm = compile({{"sarajevo.yugo", clean}}, options);
    INFO(warm->diagnostics.render_text(warm->sources));
    REQUIRE(warm->ok());
    REQUIRE(warm->scope_statistics.trusted >= 2);
    CHECK(warm->scope_statistics.borrow_checked < warm->scope_statistics.borrow_functions);
    check_borrow_scope(*warm);
    auto scope = borrow_check_scope(*warm);
    for (size_t f = 1; f < warm->module.functions.size(); ++f) {
        const auto& name = warm->module.functions[f].name;
        if (name == "carsija.halves") {
            CHECK(scope.at(f));
        } else if (name == "carsija.first") {
            CHECK_FALSE(scope.at(f));
        }
    }
    CHECK(mir::interpret(warm->module).result == 67);
    const std::string conflict = R"(import core
import carsija
func main() -> Int {
    var values: [Int; 4] = [1, 2, 3, 4]
    let (low, high) = carsija.halves(core.write_span(&values))
    values[0] = 67
    return low[0] + high[0] + carsija.bascarsija(core.read_span(values))
}
)";
    auto failed = compile({{"mostar.yugo", conflict}}, options);
    REQUIRE_FALSE(failed->ok());
    check_equivalence({{"mostar.yugo", conflict}}, options);
}
TEST_CASE("modules with diagnostics or incomplete analyses are never recorded", "[validation]") {
    auto root = "import kervan\nfunc main() -> Int { return kervan.selam(7) }\n";
    auto compile_with = [&](std::string library, auto configure) {
        auto ledger = std::make_shared<Ledger>();
        auto options = options_with(ledger, {{"kervan", {{"kervan.yugo", std::move(library)}}}});
        configure(options);
        auto c = compile({{"bursa.yugo", root}}, options);
        auto key = key_of(*c, "kervan");
        return std::tuple{std::move(c), ledger, key};
    };
    auto plain = [](CompileOptions&) {};
    auto clean = "public func selam(_ n: Int) -> Int { return n + 60 }\n";
    auto warning = "public func selam(_ n: Int) -> Int { let unused = 67\n return n + 60 }\n";
    {
        auto [c, ledger, key] = compile_with(clean, plain);
        REQUIRE(c->ok());
        CHECK(ledger->keys.contains(key));
    }
    {
        auto [c, ledger, key] = compile_with("public func selam(_ n: Int) -> Int { return n + "
                                             "true }\n",
                                             plain);
        CHECK_FALSE(c->ok());
        CHECK(ledger->keys.empty());
    }
    for (int setting = 0; setting < 3; ++setting) {
        INFO(setting);
        auto [c, ledger, key] = compile_with(warning, [&](CompileOptions& options) {
            if (setting == 1) {
                options.warnings.enabled = false;
            } else if (setting == 2) {
                options.warnings.disabled = {"W0002"};
            }
        });
        REQUIRE(c->ok());
        CHECK(c->diagnostics.all().size() == (setting == 0 ? 1u : 0u));
        CHECK_FALSE(ledger->keys.contains(key));
        CHECK(ledger->keys.size() == 0);
    }
    auto incomplete = {
        +[](CompileOptions& options) { options.depth = CheckDepth::Types; },
        +[](CompileOptions& options) { options.body_scope = BodyScope::Reachable; },
    };
    for (auto configure : incomplete) {
        auto [c, ledger, key] = compile_with(clean, configure);
        CHECK(c->ok());
        CHECK(ledger->keys.empty());
    }
    std::atomic<bool> cancel = true;
    {
        auto [c, ledger, key] =
            compile_with(clean, [&](CompileOptions& options) { options.cancel = &cancel; });
        CHECK(c->cancelled);
        CHECK(ledger->keys.empty());
    }
    {
        auto [c, ledger, key] =
            compile_with(clean, [](CompileOptions& options) { options.warnings.limit = 0; });
        CHECK(c->ok());
        CHECK(c->scope_statistics.recorded == 1);
        auto ledger2 = std::make_shared<Ledger>();
        auto options = options_with(ledger2, {{"kervan", {{"kervan.yugo", clean}}}});
        options.warnings.limit = 0;
        auto truncated =
            compile({{"bursa.yugo", "import kervan\nfunc main() { let unused = kervan.selam(7) "
                                    "}\n"}},
                    options);
        CHECK(truncated->ok());
        CHECK(truncated->diagnostics.truncated());
        CHECK(ledger2->keys.empty());
    }
}
TEST_CASE("module keys follow sources, imports and checking options", "[validation]") {
    auto ledger = std::make_shared<Ledger>();
    Modules base{{"kervan", {{"kervan.yugo", "public func selam(_ n: Int) -> Int { return n }\n"}}},
                 {"karavan",
                  {{"karavan.yugo", "import kervan\npublic func han() -> Int { return "
                                    "kervan.selam(67) }\n"}}}};
    auto root = "import karavan\nimport core\nimport io\nfunc main() -> Int { return "
                "karavan.han() }\n";
    auto keys = [&](Modules modules, auto configure, std::string program) {
        auto options = options_with(ledger, std::move(modules));
        configure(options);
        auto c = compile({{"konya.yugo", program}}, options);
        INFO(c->diagnostics.render_text(c->sources));
        CHECK(c->ok());
        return std::tuple{key_of(*c, "kervan"), key_of(*c, "karavan"), key_of(*c, "core")};
    };
    auto plain = [](CompileOptions&) {};
    auto [kervan_key, karavan_key, core_key] = keys(base, plain, root);
    CHECK(kervan_key.size() == 64);
    CHECK(karavan_key.size() == 64);
    CHECK(kervan_key != karavan_key);
    CHECK(keys(base, plain, root) == std::tuple{kervan_key, karavan_key, core_key});
    CHECK(keys(
              base, [](CompileOptions& o) { o.warnings.enabled = false; }, root) ==
          std::tuple{kervan_key, karavan_key, core_key});
    CHECK(keys(
              base, [](CompileOptions& o) { o.test = true; }, root) ==
          std::tuple{kervan_key, karavan_key, core_key});
    CHECK(keys(base, plain,
               "import io\nimport core\nimport karavan\nfunc main() -> Int { return "
               "karavan.han() + 1 }\n") == std::tuple{kervan_key, karavan_key, core_key});
    auto edited = base;
    edited["kervan"][0].text += " ";
    auto [edited_kervan, edited_karavan, edited_core] = keys(edited, plain, root);
    CHECK(edited_kervan != kervan_key);
    CHECK(edited_karavan != karavan_key);
    CHECK(edited_core == core_key);
    auto added = base;
    added["kervan"].push_back({"kervan_extra.yugo", "func ekmek() {}\n"});
    CHECK(std::get<0>(keys(added, plain, root)) != kervan_key);
    auto renamed = base;
    renamed["kervan"][0].name = "kervan_renamed.yugo";
    CHECK(std::get<0>(keys(renamed, plain, root)) != kervan_key);
    auto core = discover_module("core", {}, "");
    REQUIRE(core.error.empty());
    core.files[0].text += "\n";
    auto custom = base;
    custom["core"] = core.files;
    auto [custom_kervan, custom_karavan, custom_core] = keys(custom, plain, root);
    CHECK(custom_kervan != kervan_key);
    CHECK(custom_core != core_key);
    auto option_changes = {
        +[](CompileOptions& o) { o.overflow_checks = false; },
        +[](CompileOptions& o) { o.borrow_check = false; },
        +[](CompileOptions& o) { o.metaprogramming_limits.depth = 32; },
        +[](CompileOptions& o) { o.target.triple = "arm64-linux"; },
    };
    for (auto configure : option_changes) {
        CHECK(std::get<0>(keys(base, configure, root)) != kervan_key);
    }
}

namespace {
struct Run {
    ProcessResult process;
    size_t trusted = 0, modules = 0, recorded = 0;
};
// `checked` reports a timeout through Catch2, whose assertions are not thread-safe: a run on
// another thread passes false and its caller checks `process.timed_out`.
Run yugoc_cached(const std::filesystem::path& cache, std::vector<std::string> arguments,
                 std::string setting = "on", bool checked = true) {
    arguments.insert(arguments.begin(), "--time-passes");
    EnvironmentOverrides environment{{"YUGO_CACHE", cache.string()},
                                     {"YUGO_VALIDATION_CACHE", std::move(setting)},
                                     {"YUGO_INCREMENTAL", "on"}};
    ProcessResult process;
    if (checked) {
        process = project_test::yugoc(cache.parent_path(), std::move(arguments), 240, environment);
    } else {
        arguments.insert(arguments.begin(), YUGO_TEST_COMPILER);
        ProcessOptions options;
        options.directory = cache.parent_path();
        options.timeout_milliseconds = 240 * 1000;
        options.input = std::string_view{};
        options.environment = environment;
        process = run_process(arguments, options);
    }
    Run run{std::move(process)};
    std::smatch match;
    static const std::regex line("validated modules: ([0-9]+) of ([0-9]+) \\(recorded ([0-9]+)\\)");
    if (std::regex_search(run.process.err, match, line)) {
        run.trusted = std::stoul(match[1]);
        run.modules = std::stoul(match[2]);
        run.recorded = std::stoul(match[3]);
    }
    return run;
}
size_t marker_count(const std::filesystem::path& cache) {
    size_t count = 0;
    std::error_code ec;
    for (auto it = std::filesystem::recursive_directory_iterator(cache / "v1" / "validated", ec);
         !ec && it != std::filesystem::recursive_directory_iterator(); it.increment(ec)) {
        count += it->is_regular_file();
    }
    return count;
}
std::vector<std::filesystem::path> markers(const std::filesystem::path& cache) {
    std::vector<std::filesystem::path> result;
    std::error_code ec;
    for (auto it = std::filesystem::recursive_directory_iterator(cache / "v1" / "validated", ec);
         !ec && it != std::filesystem::recursive_directory_iterator(); it.increment(ec)) {
        if (it->is_regular_file()) {
            result.push_back(it->path());
        }
    }
    return result;
}
}
TEST_CASE("validation cache rechecks imported bodies when borrow limits change", "[validation]") {
    TempDirectory edirne;
    auto root = edirne.path();
    auto cache = root / "cache";
    project_test::write(root / "lib/vardar/vardar.yugo", R"(
public func mostar(_ ankara: Int) -> Int {
    let drina = borrow ankara
    return drina.pointee
}
)");
    project_test::write(root / "edirne.yugo", "import vardar\nfunc main() -> Int { return 67 }");
    auto check = [&](std::string facts, std::string points) {
        return yugoc_cached(cache, {"--check", "-Ilib", "--borrow-limit=" + facts,
                                    "--borrow-limit=" + points, "edirne.yugo"});
    };
    auto cold = check("relation-facts=512", "analysis-points=65536");
    REQUIRE(cold.process.ok());
    REQUIRE(cold.recorded > 0);
    auto warm = check("analysis-points=65536", "partition-facts=512");
    REQUIRE(warm.process.ok());
    CHECK(warm.trusted == cold.modules);
    auto tight = check("relation-facts=512", "analysis-points=0");
    REQUIRE(tight.process.exit_code == 1);
    CHECK(tight.process.err.find("analysis-points") != std::string::npos);
    CHECK(tight.process.err.find("vardar.mostar") != std::string::npos);
    CHECK(check("relation-facts=512", "analysis-points=65536").trusted == cold.modules);
}

TEST_CASE("the command line records validated modules in the user cache", "[validation]") {
    TempDirectory directory;
    auto cache = directory.path() / "cache";
    auto program = directory.path() / "trabzon.yugo";
    project_test::write(program, "import core\nimport io\nfunc main() -> Int {\n"
                                 "    io.print_line(\"\\(67)\")\n    return 0\n}\n");
    auto cold = yugoc_cached(cache, {"--check", program.string()});
    REQUIRE(cold.process.exit_code == 0);
    CHECK(cold.process.err.find("analyzed bodies") != std::string::npos);
    CHECK(cold.trusted == 0);
    CHECK(cold.recorded == cold.modules);
    CHECK(cold.recorded >= 3);
    CHECK(marker_count(cache) == cold.recorded);
    auto warm = yugoc_cached(cache, {"--check", program.string()});
    REQUIRE(warm.process.exit_code == 0);
    CHECK(warm.trusted == cold.modules);
    CHECK(warm.recorded == 0);

    SECTION("the GPU simulator has its own validation markers") {
        const Strings interpret{"--interpret", "--system=host", program.string()};
        auto first = yugoc_cached(cache, interpret);
        REQUIRE(first.process.exit_code == 0);
        CHECK(first.process.out == "67\n");
        CHECK(first.trusted == 0);
        CHECK(first.recorded == cold.modules);
        auto again = yugoc_cached(cache, interpret);
        REQUIRE(again.process.exit_code == 0);
        CHECK(again.process.out == first.process.out);
        CHECK(again.trusted == first.modules);
        CHECK(yugoc_cached(cache, {"--check", program.string()}).trusted == cold.modules);
    }
    SECTION("switched off, nothing is read or written") {
        auto fresh = directory.path() / "fresh";
        auto flag = yugoc_cached(fresh, {"--check", "--validation-cache=off", program.string()});
        CHECK(flag.process.exit_code == 0);
        CHECK(flag.process.err.find("validated modules") == std::string::npos);
        auto environment = yugoc_cached(fresh, {"--check", program.string()}, "off");
        CHECK(environment.process.exit_code == 0);
        CHECK(environment.process.err.find("validated modules: no cache") != std::string::npos);
        CHECK(marker_count(fresh) == 0);
        auto bad = yugoc_cached(fresh, {"--check", "--validation-cache=maybe", program.string()});
        CHECK(bad.process.exit_code != 0);
        CHECK(bad.process.err.find("validation-cache must be on or off") != std::string::npos);
    }
    SECTION("damaged markers are ignored and rewritten") {
        auto found = markers(cache);
        REQUIRE(found.size() >= 3);
        project_test::write(found[0], "");
        project_test::write(found[1], "yugo-validated-0\n" + found[1].filename().string() + "\n");
        std::filesystem::remove(found[2]);
        std::filesystem::create_directory(found[2]);
        auto repaired = yugoc_cached(cache, {"--check", program.string()});
        CHECK(repaired.process.exit_code == 0);
        CHECK(repaired.process.err.find("error") == std::string::npos);
        CHECK(repaired.trusted == cold.modules - 3);
        CHECK(repaired.recorded == 3);
        for (size_t i = 0; i < 2; ++i) {
            CHECK(project_test::read(found[i]) ==
                  "yugo-validated-1\n" + found[i].filename().string() + "\n");
        }
        CHECK(std::filesystem::is_directory(found[2]));
        CHECK(yugoc_cached(cache, {"--check", program.string()}).trusted == cold.modules - 1);
    }
    SECTION("an unwritable cache only costs the saving") {
        auto blocked = directory.path() / "blocked";
        project_test::write(blocked, "a file where the cache directory should be");
        auto run = yugoc_cached(blocked, {"--check", program.string()});
        CHECK(run.process.exit_code == 0);
        CHECK(run.process.err.find("error") == std::string::npos);
        CHECK(run.recorded == cold.modules);
        auto again = yugoc_cached(blocked, {"--check", program.string()});
        CHECK(again.trusted == 0);
    }
    SECTION("concurrent compilers share the cache") {
        auto shared = directory.path() / "shared";
        std::vector<std::thread> threads;
        std::vector<Run> runs(4);
        for (size_t i = 0; i < runs.size(); ++i) {
            threads.emplace_back([&, i] {
                runs[i] = yugoc_cached(shared, {"--check", program.string()}, "on", false);
            });
        }
        for (auto& thread : threads) {
            thread.join();
        }
        for (const auto& run : runs) {
            INFO(run.process.out << run.process.err);
            CHECK_FALSE(run.process.timed_out);
            CHECK(run.process.exit_code == 0);
        }
        auto found = markers(shared);
        CHECK(found.size() == cold.modules);
        for (const auto& marker : found) {
            CHECK(marker.filename().string().find(".tmp-") == std::string::npos);
            CHECK(project_test::read(marker) ==
                  "yugo-validated-1\n" + marker.filename().string() + "\n");
        }
    }
}
TEST_CASE("time passes report the parts of the llvm phase after its total",
          "[validation][native]") {
    if constexpr (!project_test::native_builds) {
        SKIP("LLVM phase timings require the LLVM backend");
    }
    TempDirectory directory;
    auto cache = directory.path() / "cache";
    auto program = directory.path() / "edirne.yugo";
    project_test::write(program, "func main() -> Int {\n    print(67)\n    return 0\n}\n");
    static const std::regex line("^([a-z-]+): ([0-9.eE+-]+) ms$");
    auto phases = [](const std::string& err) {
        std::vector<std::pair<std::string, double>> found;
        std::istringstream stream(err);
        std::string text;
        std::smatch match;
        while (std::getline(stream, text)) {
            if (std::regex_match(text, match, line)) {
                found.emplace_back(match[1], std::stod(match[2]));
            }
        }
        return found;
    };
    auto executable = directory.path() / "edirne";
    auto ir = directory.path() / "edirne.ll";
    for (const Strings& arguments :
         {Strings{"--profile=release", "-o", executable.string(), program.string()},
          Strings{"--profile=debug", "--incremental=off", "-o", executable.string(),
                  program.string()},
          Strings{"-O2", "--emit-llvm", "-o", ir.string(), program.string()}}) {
        auto run = yugoc_cached(cache, arguments, "off");
        REQUIRE(run.process.exit_code == 0);
        auto found = phases(run.process.err);
        auto at = [&](std::string_view name) {
            return std::find_if(found.begin(), found.end(),
                                [&](const auto& phase) { return phase.first == name; });
        };
        auto total = at("llvm");
        REQUIRE(total != found.end());
        double parts = 0;
        auto previous = total;
        for (std::string_view name : {"llvm-ir", "llvm-opt", "llvm-codegen"}) {
            auto part = at(name);
            REQUIRE(part != found.end());
            CHECK(part > previous);
            previous = part;
            parts += part->second;
        }
        // The parts run inside the timed total; allow for clock rounding.
        CHECK(parts <= total->second + 0.5);
    }
}
TEST_CASE("validated libraries build and run the same programs", "[validation][native]") {
    TempDirectory directory;
    auto cache = directory.path() / "cache";
    auto library = directory.path() / "lib" / "kervan" / "kervan.yugo";
    project_test::write(library, R"(
import core
public func selam(_ n: Int) -> Int { return n + 60 }
@export("C") func kervan_answer(_ x: i32) -> i32 { return x + 60 }
public struct Han: core.Equatable { public let oda: Int }
)");
    auto program = directory.path() / "manisa.yugo";
    project_test::write(program, R"yugo(
import core
import io
import kervan
func main() -> Int {
    let han = kervan.Han(oda: 7)
    if han == kervan.Han(oda: 7) {
        io.print_line("\(kervan.selam(han.oda))")
    }
    return 0
}
)yugo");
    auto include = "-I" + (directory.path() / "lib").string();
    const Strings interpret{"--interpret", "--system=host", include, program.string()};
    auto off = yugoc_cached(cache, interpret, "off");
    REQUIRE(off.process.exit_code == 0);
    CHECK(off.process.out == "67\n");
    auto cold = yugoc_cached(cache, {"--check", include, program.string()});
    REQUIRE(cold.process.exit_code == 0);
    CHECK(cold.recorded >= 3);
    auto simulated = yugoc_cached(cache, interpret);
    REQUIRE(simulated.process.exit_code == 0);
    CHECK(simulated.process.out == off.process.out);
    CHECK(simulated.recorded == cold.modules);
    auto warm = yugoc_cached(cache, interpret);
    REQUIRE(warm.process.exit_code == 0);
    CHECK(warm.process.out == off.process.out);
    CHECK(warm.trusted == simulated.modules);
    if constexpr (project_test::native_builds) {
        for (auto optimization : {"-O0", "-O2"}) {
            INFO(optimization);
            auto native_off =
                yugoc_cached(cache, {"--run", optimization, include, program.string()}, "off");
            auto native_warm =
                yugoc_cached(cache, {"--run", optimization, include, program.string()});
            CHECK(native_warm.trusted == cold.modules);
            CHECK(native_off.process.exit_code == 0);
            CHECK(native_warm.process.exit_code == native_off.process.exit_code);
            CHECK(native_warm.process.out == native_off.process.out);
        }
        auto object = directory.path() / "manisa.o";
        auto emitted =
            yugoc_cached(cache, {"-c", include, program.string(), "-o", object.string()});
        REQUIRE(emitted.process.exit_code == 0);
        CHECK(emitted.trusted == cold.modules);
        auto symbols = run_process({"/usr/bin/nm", object.string()});
        CHECK(symbols.out.find("kervan_answer") != std::string::npos);
    }
}

namespace {
std::set<std::string> lowered(const Compilation& c) {
    std::set<std::string> names;
    for (size_t i = 1; i < c.module.functions.size(); ++i) {
        names.insert(c.module.functions[i].name);
    }
    return names;
}
std::vector<std::string> builtin_witnesses(const Compilation& c) {
    std::vector<std::string> names;
    for (const auto& function : c.semantics.functions) {
        if (function.builtin_witness) {
            names.push_back(function.qualified_name);
        }
    }
    return names;
}
}

TEST_CASE("core's builtin witnesses are lowered where a use requests them", "[validation]") {
    auto plain = compile({{"izmir.yugo", "import core\nfunc main() -> Int {\n    return 67\n}\n"}},
                         options_with(nullptr));
    INFO(plain->diagnostics.render_text(plain->sources));
    REQUIRE(plain->ok());
    auto witnesses = builtin_witnesses(*plain);
    CHECK(witnesses.size() > 100);
    auto names = lowered(*plain);
    for (const auto& witness : witnesses) {
        INFO(witness);
        CHECK(!names.contains(witness));
    }
    auto everything_options = options_with(nullptr);
    everything_options.lowering = LoweringScope::Everything;
    auto everything =
        compile({{"izmir.yugo", "import core\nfunc main() -> Int {\n    return 67\n}\n"}},
                everything_options);
    INFO(everything->diagnostics.render_text(everything->sources));
    REQUIRE(everything->ok());
    names = lowered(*everything);
    for (const auto& witness : witnesses) {
        INFO(witness);
        CHECK(names.contains(witness));
    }
    auto uses = compile({{"ankara.yugo", R"(import core
import text
func top<T: core.Floating>() -> T { return T.infinity }
func nan<T: core.Floating>(_ x: T) -> Bool { return x.is_nan() }
func order<T: core.Comparable>(_ a: T, _ b: T) -> core.Ordering { return a.compare(b) }
func same<T: core.Equatable>(_ a: T, _ b: T) -> Bool { return a.equals(b) }
func main() -> Int {
    let edirne: f16 = 0.5
    let shown = text.format(edirne, allocator: core.system_allocator())
    let bursa: u8 = 67
    let view = Ref<any core.Format>(borrow bursa)
    _ = view
    _ = shown
    let less = switch order(i32(1), i32(2)) { case .less: true default: false }
    if core.is_infinite(top<f16>()) && !nan(edirne) && less && same(u16(3), u16(3)) { return 67 }
    return 1
}
)"}},
                        options_with(nullptr));
    INFO(uses->diagnostics.render_text(uses->sources));
    REQUIRE(uses->ok());
    names = lowered(*uses);
    for (auto name : {"core.numeric_is_nan_f16", "core.format_f16", "core.format_u8",
                      "core.compare_i32", "core.collection_equals_u16"}) {
        INFO(name);
        CHECK(names.contains(name));
    }
    for (size_t i = 1; i < uses->module.functions.size(); ++i) {
        const auto& function = uses->module.functions[i];
        if (std::find(witnesses.begin(), witnesses.end(), function.name) != witnesses.end()) {
            INFO(function.name);
            CHECK(function.unit_kind == cfg::UnitKind::Instance);
        }
    }
    for (auto name : {"core.numeric_is_nan_bf16", "core.numeric_infinity_f16", "core.format_bf16",
                      "core.compare_u64", "core.collection_equals_u8"}) {
        INFO(name);
        CHECK(!names.contains(name));
    }
    auto result = mir::interpret(uses->module, {}, 50000000);
    INFO(result.error);
    CHECK(result.result == 67);
}

TEST_CASE("a narrowed grant is reported with the validation cache on", "[validation][authority]") {
    TempDirectory directory;
    auto cache = directory.path() / "cache";
    auto app = directory.path() / "app";
    auto grant = [&](std::string_view effects) {
        project_test::write(app / "yugo.toml",
                            project_test::manifest("app", "[dependencies]\nsat = { path = "
                                                          "\"../sat\", effects = " +
                                                              std::string(effects) + " }\n"));
    };
    grant("[\"system.Process\"]");
    project_test::write(app / "src" / "main.yugo",
                        "import sat\nfunc main() -> Int { return sat.kula() }\n");
    project_test::write(directory.path() / "sat" / "yugo.toml", project_test::manifest("sat"));
    project_test::write(directory.path() / "sat" / "src" / "sat.yugo",
                        "import system\nlet id: Int = system.Process.id()\n"
                        "public func kula() -> Int { return id - id + 67 }\n");
    EnvironmentOverrides environment{{"YUGO_CACHE", cache.string()},
                                     {"YUGO_VALIDATION_CACHE", "on"},
                                     {"YUGO_INCREMENTAL", "on"}};
    CHECK(project_test::yugoc(app, {"check"}, 240, environment).exit_code == 0);
    CHECK(project_test::yugoc(app, {"check"}, 240, environment).exit_code == 0);
    grant("[]");
    auto narrowed = project_test::yugoc(app, {"check"}, 240, environment);
    CHECK(narrowed.exit_code == 1);
    CHECK(narrowed.err.find("error[E0710]: this package is not granted 'system.Process'") !=
          std::string::npos);
}

TEST_CASE("executables lower a validated standard library only where reached",
          "[validation][reached]") {
    std::vector<SourceInput> inputs{{"sebilj.yugo", R"yugo(
import core
import io
func main() -> Int {
    io.print_line("\(60 + 7)")
    return 0
}
)yugo"}};
    auto ledger = std::make_shared<Ledger>();
    auto options = options_with(ledger);
    auto cold = compile(inputs, options);
    INFO(cold->diagnostics.render_text(cold->sources));
    REQUIRE(cold->ok());
    auto all = compile(inputs, options);
    options.lowering = LoweringScope::Reached;
    auto untrusted = compile(inputs, options_with(nullptr));
    auto unrecorded = options_with(std::make_shared<Ledger>());
    unrecorded.lowering = LoweringScope::Reached;
    auto first = compile(inputs, unrecorded);
    REQUIRE(first->ok());
    CHECK(identity(*first) == identity(*untrusted));
    CHECK(std::find(first->unlowered_modules.begin(), first->unlowered_modules.end(), true) ==
          first->unlowered_modules.end());
    CHECK(first->scope_statistics.recorded == cold->scope_statistics.recorded);
    auto reached = compile(inputs, options);
    INFO(reached->diagnostics.render_text(reached->sources));
    REQUIRE(reached->ok());
    CHECK(rendered(*reached) == rendered(*all));
    CHECK(reached->scope_statistics.recorded == 0);
    auto every = lowered(*all);
    auto some = lowered(*reached);
    CHECK(some.size() < every.size());
    CHECK(std::includes(every.begin(), every.end(), some.begin(), some.end()));
    REQUIRE(reached->unlowered_modules.size() == reached->source_modules.size());
    size_t incomplete = 0;
    for (size_t m = 0; m < reached->unlowered_modules.size(); ++m) {
        if (reached->unlowered_modules[m]) {
            ++incomplete;
            CHECK((reached->source_modules[m].builtin ||
                   standard_module_name(reached->source_modules[m].name)));
            CHECK(reached->source_modules[m].name != "Main");
        }
    }
    CHECK(incomplete >= 2);
    CHECK(reached->module.main);
    CHECK(reached->module.initializers.size() == all->module.initializers.size());
    for (size_t i = 1; i < all->module.functions.size(); ++i) {
        if (all->module.functions[i].external && !all->module.functions[i].dynamic_interface) {
            CHECK(some.contains(all->module.functions[i].name));
        }
    }
}

TEST_CASE("reached lowering leaves executables byte-identical", "[validation][reached][native]") {
    if constexpr (project_test::native_builds) {
        TempDirectory directory;
        auto cache = directory.path() / "cache";
        auto program = directory.path() / "bascarsija.yugo";
        project_test::write(program, R"yugo(
import core
import io
func main() -> Int {
    io.print_line("\(60 + 7)")
    return 67
}
)yugo");
        auto output = (directory.path() / "bascarsija").string();
        for (auto optimization : {"-O0", "-O2"}) {
            INFO(optimization);
            auto cold = yugoc_cached(cache, {optimization, "-g0", program.string(), "-o", output});
            REQUIRE(cold.process.exit_code == 0);
            auto first = project_test::read(output);
            auto warm = yugoc_cached(cache, {optimization, "-g0", program.string(), "-o", output});
            REQUIRE(warm.process.exit_code == 0);
            CHECK(warm.trusted >= 2);
            CHECK(project_test::read(output) == first);
            auto ran = run_process({output}, 60);
            CHECK(ran.exit_code == 67);
            CHECK(ran.out == "67\n");
            auto checked_cache = directory.path() / optimization / "cache";
            std::filesystem::create_directories(checked_cache);
            REQUIRE(yugoc_cached(checked_cache, {"--check", program.string()}).process.exit_code ==
                    0);
            auto after_check =
                yugoc_cached(checked_cache, {optimization, "-g0", program.string(), "-o", output});
            REQUIRE(after_check.process.exit_code == 0);
            CHECK(project_test::read(output) == first);
        }
    }
}
