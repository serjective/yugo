#include "yugo/environment.h"
#include "collection_support.h"
#include "object_audit.h"
#include "project_support.h"
#include "yugo/backend.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/json.h"
#include "yugo/support.h"
#include <catch2/catch_test_macros.hpp>
#include <cstddef>
#include <map>
#include <regex>
#include <set>
#include <sstream>

using namespace yugo;

namespace {
std::unique_ptr<Compilation> compile_for(std::string_view triple, std::string source,
                                         std::vector<SourceInput> extra = {}) {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.target.triple = std::string(triple);
    extra.insert(extra.begin(), {"balkan-environment.yugo", std::move(source)});
    return compile(std::move(extra), options);
}
bool has_code(const Compilation& c, std::string_view code) {
    return std::any_of(c.diagnostics.all().begin(), c.diagnostics.all().end(),
                       [&](const Diagnostic& d) { return d.code == code; });
}
struct Driven {
    int exit;
    std::string err;
};
Driven drive(std::vector<std::string> arguments) {
    std::ostringstream out, err;
    int exit = run_driver(arguments, out, err);
    return {exit, err.str()};
}
}

TEST_CASE("environments resolve from architecture-neutral spellings", "[environment]") {
    struct Case {
        std::string_view request, canonical, llvm;
        Architecture architecture;
        Environment environment;
    };
    const Case cases[] = {
        {"arm64-none", "aarch64-unknown-none-elf", "aarch64-unknown-none-elf", Architecture::Arm64,
         Environment::BareMetal},
        {"aarch64-none-elf", "aarch64-unknown-none-elf", "aarch64-unknown-none-elf",
         Architecture::Arm64, Environment::BareMetal},
        {"aarch64-unknown-none", "aarch64-unknown-none-elf", "aarch64-unknown-none-elf",
         Architecture::Arm64, Environment::BareMetal},
        {"x86_64-none", "x86_64-unknown-none-elf", "x86_64-unknown-none-elf", Architecture::X86_64,
         Environment::BareMetal},
        {"riscv64-none", "riscv64-unknown-none-elf", "riscv64-unknown-none-elf",
         Architecture::RiscV64, Environment::BareMetal},
    };
    for (const auto& kotor : cases) {
        CAPTURE(kotor.request);
        TargetInfo target;
        target.triple = std::string(kotor.request);
        REQUIRE(resolve_target(target).empty());
        CHECK(target.triple == kotor.canonical);
        CHECK(target_llvm_triple(target) == kotor.llvm);
        CHECK(target.architecture == kotor.architecture);
        CHECK(target.environment == kotor.environment);
        CHECK(target.os == OperatingSystem::None);
        CHECK_FALSE(target.has_runtime());
        CHECK_FALSE(target.uses_libc());
        CHECK_FALSE(target_is_host(target));
        CHECK(target_page_size(target) == 4096);
        CHECK(target_reserves_platform_register(target) ==
              (kotor.architecture == Architecture::Arm64));
    }
    for (auto [request, reserved] :
         {std::pair{"arm64-linux", false}, {"arm64-macos", true}, {"x86_64-linux", false}}) {
        CAPTURE(request);
        TargetInfo target;
        target.triple = request;
        REQUIRE(resolve_target(target).empty());
        CHECK(target.environment == Environment::Process);
        CHECK(target.has_runtime());
        CHECK(target_llvm_triple(target) ==
              target.triple + (target.os == OperatingSystem::MacOS
                                   ? std::string(default_macos_deployment_target())
                                   : std::string()));
        CHECK(target_reserves_platform_register(target) == reserved);
    }
    TargetInfo izmir;
    izmir.triple = "arm64-none";
    REQUIRE(resolve_target(izmir).empty());
    CHECK(izmir.triple != host_target_triple());
    for (auto bad : {"arm64-none-gnu", "arm64-kernel", "sparc64-none"}) {
        TargetInfo target;
        target.triple = bad;
        CHECK(resolve_target(target).find("-none (bare-metal)") != std::string::npos);
    }
}

TEST_CASE("environment constants select code and exclude process files", "[environment]") {
    const std::string source = R"(import target
@export("C", name: "kotor_value")
func kotor_value() -> Int {
    const if target.has_runtime || target.is_linux || target.is_macos || target.link_libc {
        #error("a process fact in an environment without the runtime")
    }
    const if !target.is_bare_metal {
        #error("a bare-metal environment")
    }
    return 67
}
)";
    for (auto triple : {"arm64-none", "x86_64-none", "riscv64-none"}) {
        CAPTURE(triple);
        auto c = compile_for(triple, source,
                             {{"sistem.linux.yugo", "import Missing\n%%%"},
                              {"sistem.macos.yugo", "import Missing\n%%%"}});
        INFO(c->diagnostics.render_text(c->sources));
        CHECK(c->ok());
    }
    auto process = compile_for("arm64-linux", source);
    CHECK(has_code(*process, "E0354"));
}

TEST_CASE("environments without a runtime refuse runtime options", "[environment][diagnostics]") {
    const std::string source = "@export(\"C\") func ohrid() -> Int { return 67 }\n";
    CompileOptions libc;
    libc.target.triple = "arm64-none";
    libc.target.link_libc = true;
    CompileOptions flavor;
    flavor.target.triple = "arm64-none";
    flavor.target.runtime = RuntimeFlavor::Instrumented;
    CompileOptions gpu;
    gpu.target.triple = "arm64-none";
    gpu.devices.emplace_back(std::string("metal3.1"));
    for (const auto& [options, text] :
         {std::pair{libc, "a bare-metal build has no Yugo runtime, so it cannot link libc"},
          {flavor,
           "a bare-metal build has no Yugo runtime, so it cannot use the instrumented runtime"},
          {gpu, "a bare-metal build has no Yugo runtime, so it cannot target a GPU"}}) {
        auto c = compile({{"tirana.yugo", source}}, options);
        REQUIRE(c->diagnostics.all().size() == 1);
        CHECK(c->diagnostics.all()[0].code == "E0842");
        CHECK(c->diagnostics.all()[0].message == text);
    }
    CompileOptions bare;
    bare.target.triple = "arm64-none";
    auto c = compile({{"tirana.yugo", source}}, bare);
    INFO(c->diagnostics.render_text(c->sources));
    CHECK(c->ok());
    CHECK(c->module.devices.empty());
}

TEST_CASE("the driver builds only objects without a runtime", "[environment][diagnostics]") {
    TempDirectory sarajevo;
    auto source = sarajevo.path() / "kotor.yugo";
    std::string error;
    REQUIRE(write_file(source, "@export(\"C\") func kotor() -> Int { return 67 }\n", error));
    const std::pair<std::vector<std::string>, std::string_view> refused[] = {
        {{source.string(), "-o", (sarajevo.path() / "kotor").string()},
         "link a program without a linker script"},
        {{"--run", source.string()}, "run a program"},
        {{"--interpret", source.string()}, "interpret a program"},
        {{"--test", "--interpret", source.string()}, "run tests"},
        {{"--instrument=functions", "-c", source.string(), "-o",
          (sarajevo.path() / "kotor.o").string()},
         "instrument functions"},
    };
    for (const auto& [arguments, text] : refused) {
        auto all = arguments;
        all.insert(all.begin(), "--target=arm64-none");
        CAPTURE(all);
        auto run = drive(all);
        CHECK(run.exit == 1);
        CHECK(run.err.find("E0842") != std::string::npos);
        CHECK(run.err.find(text) != std::string::npos);
    }
    auto checked = drive({"--target=arm64-none", "--check", source.string()});
    INFO(checked.err);
    CHECK(checked.exit == 0);
}

TEST_CASE("projects without a runtime check and refuse programs", "[environment]") {
    using namespace project_test;
    TempDirectory sarajevo;
    auto root = sarajevo.path() / "kotor";
    write(root / "yugo.toml", manifest("kotor", "[build]\ntarget = \"arm64-none\"\n"));
    write(root / "src" / "main.yugo", "@export(\"C\") func kotor() -> Int { return 67 }\n");
    CHECK(yugoc(root, {"check"}).exit_code == 0);
    for (auto command : {"build", "run", "test"}) {
        CAPTURE(command);
        auto refused = yugoc(root, {command});
        CHECK(refused.exit_code == 1);
        CHECK(refused.err.find("E0842") != std::string::npos);
    }
}

TEST_CASE("MIR rejects an inconsistent environment", "[environment][mir][hardening]") {
    auto c = compile_for("arm64-none", "@export(\"C\") func ohrid() -> Int { return 67 }\n");
    REQUIRE(c->ok());
    c->module.target.environment = Environment::Process;
    Diagnostics izmir;
    CHECK_FALSE(mir::verify(c->module, izmir));
    REQUIRE_FALSE(izmir.all().empty());
    CHECK(izmir.all()[0].message.find("target identity") != std::string::npos);
}

namespace {
struct Report {
    std::string text, message;
    std::vector<std::string> labels, notes;
};
std::vector<Report> runtime_reports(const Compilation& c) {
    std::vector<Report> reports;
    for (const auto& d : c.diagnostics.all()) {
        CHECK(d.code != "E0901");
        if (d.code != "E0840") {
            continue;
        }
        Report report{std::string(c.sources.text(d.span)), d.message, {}, d.notes};
        for (const auto& label : d.labels) {
            report.labels.push_back(label.message);
        }
        reports.push_back(std::move(report));
    }
    return reports;
}
bool contains(std::string_view text, std::string_view part) {
    return text.find(part) != std::string_view::npos;
}
}

TEST_CASE("E0840 reports each runtime capability once, at the code that reaches it",
          "[environment][diagnostics]") {
    auto c = compile_for("arm64-none", R"(import arm64
import core
import sync
import system

let skopje_base: Int = 60

@trace func bitola_traced() -> Int { return 1 }

func tetovo_clock() -> Int uses system.Clock {
    switch system.Clock.monotonic() {
    case .ok(let now): return now.seconds
    case .err(_): return 0
    }
}

@export("C", name: "ohrid_entry")
func ohrid_entry() -> Int {
    let shared = core.shared<Int>(67)
    let lock = sync.lock(0)
    let held = lock.with { [] (v: inout Int) -> Int in
        v += 1
        return v
    }
    let fast = arm64.is_supported(.crc)
    var map = core.hash_map<Int, Int>(capacity: 4)
    return shared.pointee + bitola_traced() + tetovo_clock() + held + skopje_base
}

func main() -> Int { return 0 }
)");
    auto reports = runtime_reports(*c);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(reports.size() == 7);
    const std::pair<std::string_view, std::string_view> expected[] = {
        {"func bitola_traced", "'Main.bitola_traced' needs the Yugo runtime (function tracing"},
        {"system.Clock.monotonic()", "'system.OsClock.monotonic' needs the Yugo runtime "
                                     "(operating-system services"},
        {"core.shared<Int>(67)", "'core.shared' needs the Yugo runtime (reference-counted"},
        {"lock.with", "'sync.Lock.with' needs the Yugo runtime (threads, blocking locks"},
        {"arm64.is_supported(.crc)", "'arm64.is_supported' needs the Yugo runtime (runtime CPU"},
        {"core.hash_map<Int, Int>(capacity: 4)", "'core.hash_map' needs the Yugo runtime "
                                                 "(operating-system entropy"},
        {"func main", "'main' needs the Yugo runtime (a program entry point"},
    };
    for (size_t i = 0; i < reports.size(); ++i) {
        CAPTURE(i, reports[i].text, reports[i].message);
        CHECK(reports[i].text.starts_with(expected[i].first));
        CHECK(reports[i].message.starts_with(expected[i].second));
        CHECK(contains(reports[i].message, "which a bare-metal build does not have"));
    }
    CHECK(reports[2].labels.back() == "reached from exported function Main.ohrid_entry");
    CHECK(reports[1].labels.front() == "called from Main.ohrid_entry");
    CHECK(std::any_of(reports[5].notes.begin(), reports[5].notes.end(), [](const auto& note) {
        return contains(note, "it also needs growable collections");
    }));
    CHECK(std::any_of(reports[3].notes.begin(), reports[3].notes.end(), [](const auto& note) {
        return note == "it needs threads, blocking locks and waiting through sync.Lock.with -> "
                       "sync.acquire_word -> sync.wait";
    }));
    CHECK(contains(c->diagnostics.render_json(c->sources), "\"code\":\"E0840\""));
}

TEST_CASE("E0840 lands on the call into the standard library", "[environment][diagnostics]") {
    auto c = compile_for("arm64-none", R"(import core
func sarajevo_fill() -> Int {
    var values = core.buffer<Int>(capacity: 4)
    values.append(67)
    return values.count()
}
@export("C", name: "kotor_entry")
func kotor_entry() -> Int {
    print(6)
    return sarajevo_fill()
}
)");
    auto reports = runtime_reports(*c);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(reports.size() == 2);
    CHECK(reports[0].text == "core.buffer<Int>(capacity: 4)");
    CHECK(contains(reports[0].message, "(growable collections"));
    CHECK(reports[0].labels ==
          std::vector<std::string>{"called from Main.kotor_entry",
                                   "reached from exported function Main.kotor_entry"});
    CHECK(reports[1].text == "print(6)");
    CHECK(contains(reports[1].message, "(standard output"));
    CHECK(reports[1].notes.back() == "format into a bare.FixedString and write it through a "
                                     "function the environment supplies, declared with "
                                     "@extern(\"C\")");
}

TEST_CASE("code that needs no runtime builds without E0840", "[environment]") {
    const std::string source = R"(import core
import sync

struct OhridPair {
    var low: Int
    var high: Int
}

func ohrid_sum(_ values: ReadSpan<Int>) -> Int {
    var total = 0
    for value in values {
        total &+= value
    }
    return total
}

func ohrid_find(_ values: borrowing [Int; 4], _ wanted: Int) -> Optional<Int> {
    for i in 0..<4 {
        if values[i] == wanted { return .some(i) }
    }
    return .none
}

func ohrid_checked(_ a: Int, _ b: Int) -> Result<Int, OhridPair> {
    switch core.checked_add(a, b) {
    case .some(let sum): return .ok(sum)
    case .none: return .err(OhridPair(low: a, high: b))
    }
}

@export("C", name: "ohrid_entry")
func ohrid_entry(_ seed: Int) -> Int {
    let table: [Int; 4] = [60, 7, seed, 0]
    let counter = sync.atomic(0)
    counter.fetch_add(1, ordering: .relaxed)
    if seed < 0 { core.panic("negative seed") }
    let found = ohrid_find(table, 7) ?? 0
    switch ohrid_checked(ohrid_sum(table[0...]), found - 1) {
    case .ok(let value): return value + counter.load(ordering: .relaxed) - 7 - found + 1
    case .err(_): return 0
    }
}
)";
    for (auto triple : {"arm64-none", "x86_64-none", "riscv64-none"}) {
        CAPTURE(triple);
        auto c = compile_for(triple, source);
        INFO(c->diagnostics.render_text(c->sources));
        CHECK(c->ok());
        CHECK(c->diagnostics.all().empty());
    }
}

TEST_CASE("MIR rejects runtime operations reached without a runtime",
          "[environment][mir][hardening]") {
    auto c = compile_for("arm64-linux", R"(@export("C", name: "ohrid_entry")
func ohrid_entry() -> Int {
    print(67)
    return 0
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    TargetInfo bare;
    bare.triple = "arm64-none";
    REQUIRE(resolve_target(bare).empty());
    REQUIRE(resolve_cpu_features(bare).empty());
    c->module.target = bare;
    Diagnostics izmir;
    CHECK_FALSE(mir::verify(c->module, izmir));
    REQUIRE_FALSE(izmir.all().empty());
    CHECK(izmir.all()[0].code == "E0901");
    CHECK(contains(izmir.all()[0].message, "needs the Yugo runtime"));
    auto unused = compile_for("arm64-linux", R"(func ohrid_unused() { print(67) }
@export("C", name: "ohrid_entry")
func ohrid_entry() -> Int { return 67 }
)");
    REQUIRE(unused->ok());
    unused->module.target = bare;
    Diagnostics sarajevo;
    CHECK(mir::verify(unused->module, sarajevo));
}

TEST_CASE("E0840 stops after 32 reports", "[environment][diagnostics]") {
    std::string source = "@export(\"C\", name: \"ohrid_entry\")\nfunc ohrid_entry() -> Int {\n";
    for (int i = 0; i < 40; ++i) {
        source += "    bitola_" + std::to_string(i) + "()\n";
    }
    source += "    return 67\n}\n";
    for (int i = 0; i < 40; ++i) {
        source += "func bitola_" + std::to_string(i) + "() { print(" + std::to_string(i) + ") }\n";
    }
    CompileOptions options;
    options.load_module = collection_test::library;
    options.target.triple = "arm64-none";
    options.max_errors = 100;
    auto c = compile({{"balkan-environment.yugo", source}}, options);
    CHECK(runtime_reports(*c).size() == 32);
}

#ifdef YUGO_HAS_LLVM
namespace {
std::string emitted(Compilation& c, OutputKind kind, unsigned optimization) {
    auto output = emit_llvm(c.module, c.sources, c.diagnostics, {kind, optimization, true});
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(output.success);
    return output.bytes;
}
}

TEST_CASE("objects without a runtime need only the environment interface",
          "[environment][native]") {
    const std::string source = R"(import core
func izmir_sum(_ values: ReadSpan<Int>) -> Int {
    var total = 0
    for value in values {
        total += value
    }
    return total
}
func izmir_unused() { print(67) }
@export("C", name: "izmir_entry")
func izmir_entry(_ seed: Int) -> Int {
    let table: [Int; 4] = [60, 7, seed, 0]
    if seed < 0 { core.panic("negative seed") }
    return izmir_sum(table[0...])
}
)";
    const std::set<std::string> allowed{"yugo_env_trap", "memcpy", "memmove", "memset"};
    for (auto [triple, llvm] : {std::pair{"arm64-none", "aarch64-unknown-none-elf"}}) {
        auto c = compile_for(triple, source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        for (unsigned optimization : {0u, 2u}) {
            CAPTURE(triple, optimization);
            auto object = emitted(*c, OutputKind::Object, optimization);
            for (const auto& symbol : object_audit::undefined_symbols(object)) {
                CAPTURE(symbol);
                CHECK(allowed.count(symbol));
            }
            auto sections = object_audit::section_names(object);
            auto has = [&](std::string_view name) {
                return std::find(sections.begin(), sections.end(), name) != sections.end();
            };
            for (auto forbidden : {".ctors", ".init_array", ".eh_frame", ".data.rel.ro"}) {
                CAPTURE(forbidden);
                CHECK_FALSE(has(forbidden));
            }
            CHECK(has(".text.izmir_entry"));
            CHECK(has(".rodata.yugo_trap_sites"));
            for (const auto& relocation : object_audit::relocations(object)) {
                CAPTURE(relocation.section, relocation.type);
                CHECK_FALSE(object_audit::aarch64_got_or_tls(relocation.type));
            }
            auto ir = emitted(*c, OutputKind::LLVM, optimization);
            CHECK(contains(ir, std::string("target triple = \"") + llvm + "\""));
            CHECK_FALSE(contains(ir, "llvm.global_ctors"));
            CHECK_FALSE(contains(ir, "_yugo_rt_"));
            CHECK_FALSE(contains(ir, "@main("));
            CHECK(contains(ir, "+reserve-x18"));
            CHECK(std::regex_search(ir, std::regex(R"(define dso_local [^\n]*@izmir_entry\()")));
            CHECK(contains(ir, "declare dso_local void @yugo_env_trap("));
            CHECK_FALSE(contains(ir, "uwtable"));
        }
    }
    auto process = compile_for("arm64-linux", source);
    REQUIRE(process->ok());
    auto ir = emitted(*process, OutputKind::LLVM, 0);
    CHECK(contains(ir, "llvm.global_ctors"));
    CHECK_FALSE(contains(ir, "+reserve-x18"));
    CHECK_FALSE(contains(ir, "yugo_env_trap"));
    CHECK(contains(ir, "uwtable"));
    CHECK_FALSE(contains(ir, "dso_local"));
    auto process_object = emitted(*process, OutputKind::Object, 0);
    auto process_sections = object_audit::section_names(process_object);
    CHECK(std::find(process_sections.begin(), process_sections.end(), ".eh_frame") !=
          process_sections.end());
}

TEST_CASE("trap sites describe each check to the environment", "[environment][native]") {
    auto c = compile_for("arm64-none", R"(import core
@export("C", name: "kars_add") func kars_add(_ a: Int, _ b: Int) -> Int { return a + b }
@export("C", name: "kars_divide") func kars_divide(_ a: Int, _ b: Int) -> Int { return a / b }
@export("C", name: "kars_shift") func kars_shift(_ a: Int, _ b: Int) -> Int { return a << b }
@export("C", name: "kars_index")
func kars_index(_ i: Int) -> Int {
    let table: [Int; 4] = [60, 7, 0, 67]
    return table[i]
}
@export("C", name: "kars_narrow") func kars_narrow(_ a: Int) -> Int { return Int(i8(a)) }
@export("C", name: "kars_check")
func kars_check(_ a: Int) -> Int {
    assert(a == 67)
    return a
}
@export("C", name: "kars_stop")
func kars_stop(_ a: Int) -> Int {
    if a < 0 { core.panic("kars stopped") }
    return a
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto ir = emitted(*c, OutputKind::LLVM, 0);
    std::regex site(R"(@yugo\.trap_site[.0-9]* = private unnamed_addr constant \{ i32, i32, i32, )"
                    R"(i32, ptr, ptr \} \{ i32 (\d+), i32 (\d+), i32 (\d+), i32 (\d+), )");
    std::set<uint32_t> kinds;
    std::map<uint32_t, std::set<uint32_t>> operands;
    std::map<uint32_t, uint32_t> lines;
    for (auto it = std::sregex_iterator(ir.begin(), ir.end(), site); it != std::sregex_iterator();
         ++it) {
        auto kind = uint32_t(std::stoul((*it)[1]));
        kinds.insert(kind);
        operands[kind].insert(uint32_t(std::stoul((*it)[2])));
        lines[kind] = uint32_t(std::stoul((*it)[3]));
    }
    for (uint32_t kind : {YUGO_TRAP_OVERFLOW, YUGO_TRAP_DIVISION_BY_ZERO,
                          YUGO_TRAP_DIVISION_OVERFLOW, YUGO_TRAP_SHIFT, YUGO_TRAP_BOUNDS,
                          YUGO_TRAP_CONVERSION, YUGO_TRAP_ASSERT, YUGO_TRAP_PANIC}) {
        CAPTURE(kind);
        CHECK(kinds.count(kind));
    }
    CHECK(operands[YUGO_TRAP_ASSERT] == std::set<uint32_t>{YUGO_OPERANDS_SIGNED});
    CHECK(operands[YUGO_TRAP_PANIC] == std::set<uint32_t>{YUGO_OPERANDS_BYTES});
    CHECK(operands[YUGO_TRAP_BOUNDS] == std::set<uint32_t>{YUGO_OPERANDS_NONE});
    CHECK(lines[YUGO_TRAP_BOUNDS] == 8);
    CHECK(lines[YUGO_TRAP_ASSERT] == 13);
    CHECK(contains(ir, "declare dso_local void @yugo_env_trap(ptr, i64, i64)"));
    CHECK(contains(ir, "c\"index out of bounds\\00\""));
}

TEST_CASE("the trap site record matches its C header", "[environment][native]") {
    static_assert(sizeof(yugo_trap_site) == 32 && alignof(yugo_trap_site) == 8);
    auto c = compile_for("arm64-none", R"(import raw
@export("C", name: "ohrid_size")
func ohrid_size() -> Int { return raw.size_of<raw.TrapSite>() }
@export("C", name: "yugo_env_trap")
unsafe func ohrid_trap(_ site: *raw.TrapSite, _ a: u64, _ b: u64) -> Never {
    if site.pointee.kind == raw.trap_bounds && site.pointee.operands == raw.operands_none {
        while true {}
    }
    while true {}
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto type = c->module.types.named("raw.TrapSite");
    REQUIRE(type);
    auto layout = c->module.types.layout(type, c->module.target);
    REQUIRE(layout);
    CHECK(layout->size == sizeof(yugo_trap_site));
    CHECK(layout->alignment == alignof(yugo_trap_site));
    const size_t offsets[] = {offsetof(yugo_trap_site, kind), offsetof(yugo_trap_site, operands),
                              offsetof(yugo_trap_site, line), offsetof(yugo_trap_site, column),
                              offsetof(yugo_trap_site, file), offsetof(yugo_trap_site, message)};
    for (size_t i = 0; i < std::size(offsets); ++i) {
        CHECK(c->module.types.field_offset(type, i, c->module.target) == offsets[i]);
    }
    const std::pair<std::string_view, uint32_t> constants[] = {
        {"trap_overflow", YUGO_TRAP_OVERFLOW},  {"trap_bounds", YUGO_TRAP_BOUNDS},
        {"trap_panic", YUGO_TRAP_PANIC},        {"trap_runtime", YUGO_TRAP_RUNTIME},
        {"trap_argument", YUGO_TRAP_ARGUMENT},  {"operands_bytes", YUGO_OPERANDS_BYTES},
        {"operands_float", YUGO_OPERANDS_FLOAT}};
    std::string error;
    auto text =
        read_file(std::filesystem::path(YUGO_TEST_STDLIB) / "raw" / "environment.yugo", error);
    REQUIRE(text);
    for (const auto& [name, value] : constants) {
        CAPTURE(name);
        CHECK(contains(*text, "public const " + std::string(name) +
                                  ": u32 = " + std::to_string(value) + "\n"));
    }
    auto object = emitted(*c, OutputKind::Object, 2);
    CHECK(object_audit::undefined_symbols(object).empty());
}

namespace {
std::filesystem::path baremetal_fixture(std::string_view name) {
    return std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "tests/fixtures/baremetal" /
           std::string(name);
}
std::optional<std::string> qemu() {
    if (auto chosen = process_environment("YUGO_TEST_QEMU"); chosen && !chosen->empty()) {
        return chosen;
    }
#ifdef YUGO_TEST_QEMU
    return std::string(YUGO_TEST_QEMU);
#else
    return std::nullopt;
#endif
}
}

TEST_CASE("the driver links bare-metal images with a linker script", "[environment][native]") {
    TempDirectory sarajevo;
    auto image = sarajevo.path() / "kotor.elf";
    std::vector<std::string> sources{baremetal_fixture("kotor.yugo").string(),
                                     baremetal_fixture("start.yugo").string()};
    auto linked =
        drive({"--target=arm64-none", "--linker-script=" + baremetal_fixture("virt.ld").string(),
               sources[0], sources[1], "-o", image.string()});
    INFO(linked.err);
    REQUIRE(linked.exit == 0);
    std::string error;
    auto bytes = read_file(image, error);
    REQUIRE(bytes);
    CHECK(object_audit::read(*bytes, 0x18, 8) == 0x40080000);
    CHECK(object_audit::undefined_symbols(*bytes).empty());
    auto listing = sarajevo.path() / "kotor.ll";
    REQUIRE(drive({"--target=arm64-none", "-O2", "--emit-llvm", sources[0], sources[1], "-o",
                   listing.string()})
                .exit == 0);
    auto ir = read_file(listing, error);
    REQUIRE(ir);
    std::smatch memset;
    REQUIRE(std::regex_search(*ir, memset, std::regex(R"(define [^\n]*@memset\([^\n]*#(\d+))")));
    CHECK(std::regex_search(
        *ir, std::regex("attributes #" + memset[1].str() + R"( = \{[^\n]*"no-builtins")")));
    auto report = sarajevo.path() / "kotor.stack.json";
    auto reported = drive(
        {"--target=arm64-none", "-O0", "--linker-script=" + baremetal_fixture("virt.ld").string(),
         "--stack-usage=" + report.string(), sources[0], sources[1], "-o", image.string()});
    INFO(reported.err);
    REQUIRE(reported.exit == 0);
    auto text = read_file(report, error);
    REQUIRE(text);
    auto document = json::parse(*text);
    REQUIRE(document.value);
    std::map<std::string, const json::Value*> functions;
    for (const auto& function : document.value->find("functions")->items()) {
        functions[std::string(*function.string_field("symbol"))] = &function;
    }
    REQUIRE(functions.contains("kotor_main"));
    CHECK(functions["kotor_main"]->string_field("unknown") ==
          "an indirect call in 'Main.kotor_main'");
    REQUIRE(functions.contains("yugo_env_trap"));
    CHECK(functions["yugo_env_trap"]->integer_field("stack") > 0);
    for (const auto& [symbol, function] : functions) {
        auto name = function->string_field("name");
        if (!symbol.starts_with("yugo_") || symbol.starts_with("yugo_env_") || !name ||
            name->empty()) {
            continue;
        }
        auto base = std::string(*name);
        base = base.substr(0, base.find('<'));
        base = base.substr(base.rfind('.') + 1);
        CAPTURE(symbol, *name);
        CHECK(contains(symbol, "_" + base));
    }
    auto unscripted = drive({"--target=arm64-none", sources[0], sources[1], "-o", image.string()});
    CHECK(unscripted.exit == 1);
    CHECK(contains(unscripted.err, "E0842"));
    CHECK(contains(unscripted.err, "--linker-script=FILE"));
    auto process =
        drive({"--target=arm64-linux", "--linker-script=" + baremetal_fixture("virt.ld").string(),
               "--check", sources[0]});
    CHECK(process.exit == 1);
    CHECK(contains(process.err, "--linker-script links bare-metal images"));
}

TEST_CASE("bare-metal images boot under QEMU", "[baremetal][native]") {
    auto emulator = qemu();
    if (!emulator) {
        SKIP("qemu-system-aarch64 is unavailable (set YUGO_TEST_QEMU)");
    }
    TempDirectory sarajevo;
    struct Run {
        std::string_view start, features;
        int exit;
        std::string output;
    };
    const std::string ready = "kotor 67\nkotor heap=67 43\nkotor lists timers=81 tasks=2/6\n"
                              "kotor exceptions svc=67 brk=7 result=67 masked\n";
    for (const auto& run :
         {Run{"start.yugo", "", 67, ready},
          Run{"start_trap.yugo", "", 100 + YUGO_TRAP_BOUNDS, ready + "kotor trap\n"},
          Run{"start_fault.yugo", "", 0x25,
              ready + "kotor fault class=0x25 status=0x0 far=0x67000000000000\n"},
          Run{"start_simd.yugo", "--cpu-features=+simd", 67, ready}}) {
        for (auto [optimization, protection] : {std::pair{"-O0", "--branch-protection=none"},
                                                {"-O2", "--branch-protection=none"},
                                                {"-O2", "--branch-protection=pac-ret+bti"}}) {
            CAPTURE(run.start, optimization, protection);
            auto image = sarajevo.path() / (std::string(run.start) + optimization + ".elf");
            // Before MMU setup QEMU models Device memory: unaligned accesses fault.
            // Every image needs strict alignment; cortex-a72 runs PAC and BTI as NOPs.
            std::vector<std::string> arguments{
                "--target=arm64-none",
                optimization,
                protection,
                std::string(protection).ends_with("none") ? "-g0" : "-g",
                "--strict-align",
                "--linker-script=" + baremetal_fixture("virt.ld").string(),
                baremetal_fixture("kotor.yugo").string(),
                baremetal_fixture(run.start).string(),
                "-o",
                image.string()};
            if (!run.features.empty()) {
                arguments.emplace_back(run.features);
            }
            auto linked = drive(arguments);
            INFO(linked.err);
            REQUIRE(linked.exit == 0);
            auto booted = run_process({*emulator, "-machine", "virt-8.1,gic-version=3", "-cpu",
                                       "cortex-a72", "-nographic", "-semihosting", "-monitor",
                                       "none", "-kernel", image.string()},
                                      30);
            INFO(booted.err);
            CHECK_FALSE(booted.timed_out);
            CHECK(booted.exit_code == run.exit);
            CHECK(booted.out == run.output);
        }
    }
}
#endif

namespace {
const std::string fp_source = R"(import simd

func ankara_scale(_ value: Int) -> Int {
    let factor: f64 = 1.5
    return Int(f64(value) * factor)
}

func ankara_lanes() -> Int {
    let lanes: simd.Vector<i32, 4> = [1, 2, 3, 4]
    return Int(lanes[0])
}

unsafe func ankara_asm(_ x: Int) -> Int {
    return asm("mov {r}, {x}", x: in x, r: out Int, clobbers: ["v0"])
}

@export("C", name: "ankara_entry")
func ankara_entry(_ value: Int) -> Int {
    unsafe { return ankara_scale(value) + ankara_lanes() + ankara_asm(value) }
}

@export("C", name: "ankara_half")
func ankara_half(_ value: f64) -> Int { return 0 }
)";
std::unique_ptr<Compilation> compile_with(std::string_view triple, std::string_view features,
                                          const std::string& source) {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.target.triple = std::string(triple);
    options.target.cpu_feature_request = std::string(features);
    return compile({{"balkan-environment.yugo", source}}, options);
}
std::vector<std::pair<std::string, std::string>> fp_reports(const Compilation& c) {
    std::vector<std::pair<std::string, std::string>> reports;
    for (const auto& d : c.diagnostics.all()) {
        CHECK(d.code != "E0901");
        if (d.code == "E0841") {
            reports.push_back({std::string(c.sources.text(d.span)), d.message});
        }
    }
    return reports;
}
}

TEST_CASE("E0841 reports FP/SIMD registers reached without them", "[environment][diagnostics]") {
    auto c = compile_with("arm64-none", "", fp_source);
    INFO(c->diagnostics.render_text(c->sources));
    auto reports = fp_reports(*c);
    REQUIRE(reports.size() == 4);
    CHECK(reports[0].first == "let factor: f64 = 1.5");
    CHECK(reports[0].second == "a value of type 'f64' uses floating-point or SIMD registers, "
                               "which this bare-metal build does not use");
    CHECK(reports[1].first == "let lanes: simd.Vector<i32, 4> = [1, 2, 3, 4]");
    CHECK(contains(reports[2].first, "asm(\"mov {r}, {x}\""));
    CHECK(reports[2].second.starts_with("this assembly uses floating-point or SIMD registers"));
    CHECK(reports[3].first == "_");
    CHECK(reports[3].second.starts_with("a value of type 'f64'"));
    CHECK(contains(c->diagnostics.render_json(c->sources), "\"code\":\"E0841\""));
    auto bare = compile_with("arm64-none", "+simd", fp_source);
    INFO(bare->diagnostics.render_text(bare->sources));
    CHECK(bare->ok());
    CHECK(bare->module.target.simd);
    auto process = compile_with("arm64-linux", "", fp_source);
    INFO(process->diagnostics.render_text(process->sources));
    CHECK(process->ok());
    CHECK(process->module.target.simd);
}

TEST_CASE("clobber_abi leaves vector registers alone without FP/SIMD", "[environment]") {
    const std::string source = R"(@export("C", name: "ohrid_hook") func ohrid_hook() {}
@export("C", name: "ohrid_call")
unsafe func ohrid_call() {
    asm("bl {f}", f: sym ohrid_hook, clobber_abi: .c)
}
)";
    for (auto [triple, vectors] : {std::pair{"arm64-none", 0u}, {"arm64-linux", ~0u}}) {
        CAPTURE(triple);
        auto c = compile_with(triple, "", source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        bool found = false;
        for (const auto& function : c->module.functions) {
            for (const auto& block : function.asm_blocks) {
                found = true;
                CHECK(block.vector_clobbers == vectors);
            }
        }
        CHECK(found);
    }
}

TEST_CASE("MIR rejects FP/SIMD registers reached without them", "[environment][mir][hardening]") {
    auto c = compile_with("arm64-linux", "",
                          "@export(\"C\", name: \"ohrid_entry\")\n"
                          "func ohrid_entry(_ x: Int) -> Int {\n"
                          "    let y: f64 = 2.5\n    return x + Int(y)\n}\n");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    TargetInfo bare;
    bare.triple = "arm64-none";
    REQUIRE(resolve_target(bare).empty());
    REQUIRE(resolve_cpu_features(bare).empty());
    CHECK_FALSE(bare.simd);
    c->module.target = bare;
    Diagnostics izmir;
    CHECK_FALSE(mir::verify(c->module, izmir));
    REQUIRE_FALSE(izmir.all().empty());
    CHECK(contains(izmir.all()[0].message, "uses FP/SIMD registers"));
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("objects without FP/SIMD use only general registers", "[environment][native]") {
    const std::string source = R"(@repr("C")
struct TiranaRecord {
    var a: i64
    var b: i64
    var c: i64
    var d: i64
    var e: i64
    var f: i64
    var g: i64
    var h: i64
}
@export("C", name: "tirana_copy")
unsafe func tirana_copy(_ to: *mut TiranaRecord, _ from: *TiranaRecord) {
    to.pointee = from.pointee
}
@export("C", name: "mostar_fill")
unsafe func mostar_fill(_ p: *mut i64, _ n: Int) {
    for k in 0..<n {
        p[k] = 0
    }
}
@export("C", name: "bursa_sum")
unsafe func bursa_sum(_ p: *i64, _ n: Int) -> i64 {
    var total: i64 = 0
    for k in 0..<n {
        total &+= p[k]
    }
    return total
}
)";
    std::regex vector_register(R"(\t[a-z][a-z0-9.]*\t[^\n]*\b[qvdsh][0-9]+\b)");
    for (auto [triple, general] : {std::pair{"arm64-none", true}, {"arm64-linux", false}}) {
        auto c = compile_with(triple, "", source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        for (unsigned optimization : {0u, 2u}) {
            CAPTURE(triple, optimization);
            auto ir = emitted(*c, OutputKind::LLVM, optimization);
            CHECK(contains(ir, ",-fp-armv8,-neon\"") == general);
            CHECK_FALSE(
                (general && std::regex_search(ir, std::regex(R"(<\d+ x |\bdouble\b|\bfloat\b)"))));
            auto object = emitted(*c, OutputKind::Object, optimization);
            for (const auto& symbol : object_audit::undefined_symbols(object)) {
                CHECK_FALSE((symbol.starts_with("__") && contains(symbol, "f3")));
            }
#ifdef YUGO_TEST_OBJDUMP
            TempDirectory sarajevo;
            auto path = sarajevo.path() / "tirana.o";
            std::string error;
            REQUIRE(write_file(path, object, error));
            auto listed =
                run_process({YUGO_TEST_OBJDUMP, "-d", "--no-show-raw-insn", path.string()});
            REQUIRE(listed.ok());
            if (general) {
                CHECK_FALSE(std::regex_search(listed.out, vector_register));
            } else if (optimization == 2) {
                CHECK(std::regex_search(listed.out, vector_register));
            }
#endif
        }
    }
}

TEST_CASE("branch protection and strict alignment follow clang", "[environment][native]") {
    const std::string source = "@export(\"C\", name: \"skopje_value\")\n"
                               "func skopje_value(_ x: Int) -> Int { return x + 67 }\n";
    auto c = compile_with("arm64-none", "", source);
    REQUIRE(c->ok());
    struct Mode {
        bool sign, targets;
    };
    for (auto mode : {Mode{true, false}, Mode{false, true}, Mode{true, true}, Mode{false, false}}) {
        CAPTURE(mode.sign, mode.targets);
        BackendOptions options{OutputKind::LLVM, 2, true};
        options.sign_return_address = mode.sign;
        options.branch_targets = mode.targets;
        options.strict_align = mode.sign;
        auto ir = emit_llvm(c->module, c->sources, c->diagnostics, options);
        REQUIRE(ir.success);
        CHECK(contains(ir.bytes, "\"sign-return-address\"=\"non-leaf\" "
                                 "\"sign-return-address-key\"=\"a_key\"") == mode.sign);
        CHECK(contains(ir.bytes, "!\"sign-return-address\", i32 2}") == mode.sign);
        CHECK(contains(ir.bytes, "\"branch-target-enforcement\"") == mode.targets);
        CHECK(contains(ir.bytes, "!\"branch-target-enforcement\", i32 2}") == mode.targets);
        CHECK(contains(ir.bytes, ",+strict-align\"") == mode.sign);
        options.kind = OutputKind::Object;
        auto object = emit_llvm(c->module, c->sources, c->diagnostics, options);
        REQUIRE(object.success);
        auto sections = object_audit::section_names(object.bytes);
        CHECK((std::find(sections.begin(), sections.end(), ".note.gnu.property") !=
               sections.end()) == (mode.sign || mode.targets));
    }
}
#endif
