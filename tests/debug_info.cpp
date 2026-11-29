#include "debug_support.h"
#include <sstream>

using namespace yugo;

namespace {
[[maybe_unused]] constexpr std::string_view sarajevo_source = R"(import core
enum Kahve {
    case turkish(Int)
    case bosnian
}
struct Sofra {
    let dishes: Int
    let wide: i64
    let name: StaticString
}
func sarajevo(order: Kahve, table: borrowing Sofra) -> Int {
    let bascarsija = 60
    var total = bascarsija
    switch order {
    case .turkish(let fildzan): total += fildzan
    case .bosnian: total += 0
    }
    let shared = core.shared(Sofra(dishes: 3, wide: 1, name: "mostar"))
    let optional: Int? = .some(table.dishes)
    print(total)
    return total + table.dishes - 2
}
func main() -> Int {
    let sofra = Sofra(dishes: 2, wide: 67, name: "ohrid")
    return sarajevo(order: .turkish(7), table: sofra)
}
)";
[[maybe_unused]] std::string llvm_ir(Compilation& c, DebugInfoLevel level,
                                     unsigned optimization = 0) {
    Diagnostics diagnostics;
    BackendOptions options;
    options.kind = OutputKind::LLVM;
    options.optimization = optimization;
    options.debug_info = level;
    auto emitted = emit_llvm(c.module, c.sources, diagnostics, options);
    INFO(diagnostics.render_text(c.sources));
    REQUIRE(emitted.success);
    return emitted.bytes;
}
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("debug info levels describe functions, scopes, variables and types",
          "[debugging][debuginfo]") {
    auto c = debug_test::compile(std::string(sarajevo_source), {}, "/tmp/balkan/sarajevo.yugo");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto none = llvm_ir(*c, DebugInfoLevel::None);
    CHECK(none.find("!DICompileUnit") == std::string::npos);
    CHECK(none.find("!dbg") == std::string::npos);
    auto lines = llvm_ir(*c, DebugInfoLevel::Lines);
    CHECK(lines.find("emissionKind: LineTablesOnly") != std::string::npos);
    CHECK(lines.find("DILocalVariable") == std::string::npos);
    CHECK(lines.find("!DISubprogram(name: \"sarajevo\"") != std::string::npos);
    auto full = llvm_ir(*c, DebugInfoLevel::Full);
    CHECK(full.find("emissionKind: FullDebug") != std::string::npos);
    CHECK(full.find("language: DW_LANG_C11") != std::string::npos);
    CHECK(full.find("producer: \"yugoc 0.1.0 (MIR 1) debuginfo=3\"") != std::string::npos);
    CHECK(full.find("!DIFile(filename: \"sarajevo.yugo\", directory: \"/tmp/balkan\")") !=
          std::string::npos);
    CHECK(full.find("!DINamespace(name: \"Main\"") != std::string::npos);
    CHECK(full.find("!{i32 7, !\"Dwarf Version\", i32 5}") != std::string::npos);
    for (auto variable :
         {"bascarsija", "total", "fildzan", "shared", "optional", "order", "table", "sofra"}) {
        INFO(variable);
        CHECK(full.find("DILocalVariable(name: \"" + std::string(variable) + "\"") !=
              std::string::npos);
    }
    CHECK(full.find("DILocalVariable(name: \"order\", arg: 1") != std::string::npos);
    CHECK(full.find("DILocalVariable(name: \"shared.live\"") != std::string::npos);
    CHECK(full.find("DILexicalBlock(") != std::string::npos);
    CHECK(full.find("!DIExpression(DW_OP_deref)") != std::string::npos);
    mir::LayoutTable layouts(c->module.types, c->module.target);
    auto sofra = c->module.types.named("Main.Sofra");
    REQUIRE(sofra);
    const auto& offsets = layouts.field_offsets(sofra);
    REQUIRE(offsets.size() == 3);
    CHECK(full.find("name: \"wide\", scope:") != std::string::npos);
    CHECK(full.find("offset: " + std::to_string(offsets[2] * 8)) != std::string::npos);
    CHECK(full.find("name: \"Kahve.Case\"") != std::string::npos);
    CHECK(full.find("name: \"SharedControl<Main.Sofra>\"") != std::string::npos);
    CHECK(full.find("name: \"value\", scope:") != std::string::npos);
    CHECK(full.find("name: \"allocator\", scope:") != std::string::npos);
    CHECK(full.find("name: \"Shared<Main.Sofra>\"") != std::string::npos);
    CHECK(full.find("name: \"i64\"") != std::string::npos);
    auto optimized = llvm_ir(*c, DebugInfoLevel::Full, 2);
    CHECK(optimized.find("isOptimized: true") != std::string::npos);
}
TEST_CASE("debug information never changes generated machine code", "[debugging][debuginfo]") {
#ifndef YUGO_TEST_OBJDUMP
    SKIP("llvm-objdump is unavailable");
#else
    std::vector<std::string> programs{std::string(sarajevo_source)};
    for (auto name : {"closures", "async", "generics", "dynamic-protocols", "maps", "patterns",
                      "formatting", "generators"}) {
        std::string error;
        auto text = read_file(
            debug_test::source_root() / "examples" / (std::string(name) + ".yugo"), error);
        REQUIRE(text);
        programs.push_back(*text);
    }
    TempDirectory directory;
    for (size_t p = 0; p < programs.size(); ++p) {
        auto c = debug_test::compile(programs[p]);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        for (unsigned optimization : {0u, 2u}) {
            std::vector<std::string> listings;
            for (auto level : {DebugInfoLevel::None, DebugInfoLevel::Lines, DebugInfoLevel::Full}) {
                Diagnostics diagnostics;
                BackendOptions options;
                options.optimization = optimization;
                options.debug_info = level;
                auto object = emit_llvm(c->module, c->sources, diagnostics, options);
                REQUIRE(object.success);
                std::string error;
                auto path = directory.path() / ("kotor" + std::to_string(p) + ".o");
                REQUIRE(write_file(path, object.bytes, error));
                auto listing = run_process({YUGO_TEST_OBJDUMP, "-d", "--no-show-raw-insn",
                                            "--no-leading-headers", path.string()},
                                           60);
                REQUIRE(listing.ok());
                listings.push_back(listing.out);
            }
            INFO("program " << p << " at O" << optimization);
            CHECK(listings[0] == listings[1]);
            CHECK(listings[0] == listings[2]);
        }
    }
#endif
}
TEST_CASE("reachable callbacks keep source debug names in native and LLVM outputs",
          "[debugging][debuginfo][native]") {
    auto edirne_compilation = debug_test::compile(R"(
@export("C", name: "edirne_export")
func edirne(_ kahve: Int) -> Int {
    let lokum = kahve + 7
    return lokum
}
func ohrid_unreached(_ boza: Int) -> Int { return boza - 7 }
func main() -> Int {
    let sarajevo: (Int) -> Int = edirne
    return sarajevo(60)
}
)");
    INFO(edirne_compilation->diagnostics.render_text(edirne_compilation->sources));
    REQUIRE(edirne_compilation->ok());
    auto sarajevo_ir = llvm_ir(*edirne_compilation, DebugInfoLevel::Full);
    CHECK(sarajevo_ir.find("%kahve") != std::string::npos);
    CHECK(sarajevo_ir.find("DISubprogram(name: \"edirne\"") != std::string::npos);
    CHECK(sarajevo_ir.find("DISubprogram(name: \"ohrid_unreached\"") == std::string::npos);
    TempDirectory mostar_directory;
    for (unsigned edirne_optimization : {0u, 2u}) {
        for (auto edirne_kind : {OutputKind::Object, OutputKind::Assembly}) {
            Diagnostics sarajevo_diagnostics;
            BackendOptions kahve_options;
            kahve_options.kind = edirne_kind;
            kahve_options.optimization = edirne_optimization;
            kahve_options.debug_info = DebugInfoLevel::Full;
            auto edirne_output = emit_llvm(edirne_compilation->module, edirne_compilation->sources,
                                           sarajevo_diagnostics, kahve_options);
            INFO(sarajevo_diagnostics.render_text(edirne_compilation->sources));
            REQUIRE(edirne_output.success);
            if (edirne_kind == OutputKind::Assembly) {
                CHECK(edirne_output.bytes.find("edirne_export") != std::string::npos);
                continue;
            }
#ifdef YUGO_TEST_DWARFDUMP
            auto mostar_object = mostar_directory.path() / "edirne.o";
            std::string mostar_error;
            REQUIRE(write_file(mostar_object, edirne_output.bytes, mostar_error));
            debug_test::require_verified_dwarf(mostar_object);
            auto sarajevo_dwarf =
                run_process({YUGO_TEST_DWARFDUMP, "--debug-info", mostar_object.string()}, 60);
            INFO(sarajevo_dwarf.out + sarajevo_dwarf.err);
            REQUIRE(sarajevo_dwarf.ok());
            for (auto kahve_name : {"edirne", "kahve", "lokum"}) {
                CHECK(sarajevo_dwarf.out.find("\"" + std::string(kahve_name) + "\"") !=
                      std::string::npos);
            }
#endif
        }
        auto edirne_binary =
            debug_test::debug_binary(*edirne_compilation, mostar_directory.path(),
                                     DebugInfoLevel::Full, edirne_optimization, "edirne");
        auto sarajevo_run = run_process({edirne_binary.string()}, 60);
        INFO(sarajevo_run.out + sarajevo_run.err);
        CHECK(sarajevo_run.exit_code == 67);
    }
}
#ifdef YUGO_TEST_DWARFDUMP
TEST_CASE("debug information verifies for every example at both levels", "[debugging][debuginfo]") {
    TempDirectory directory;
    for (const auto& path : debug_test::example_programs()) {
        INFO(path.string());
        std::string error;
        auto text = read_file(path, error);
        REQUIRE(text);
        CompileOptions options;
        options.require_main = true;
        auto c = debug_test::compile(*text, options, path.string());
        REQUIRE(c->ok());
        for (unsigned optimization : {0u, 2u}) {
            for (auto level : {DebugInfoLevel::Lines, DebugInfoLevel::Full}) {
                Diagnostics diagnostics;
                BackendOptions backend;
                backend.optimization = optimization;
                backend.debug_info = level;
                auto object = emit_llvm(c->module, c->sources, diagnostics, backend);
                INFO(diagnostics.render_text(c->sources));
                REQUIRE(object.success);
                auto file = directory.path() / "nis.o";
                REQUIRE(write_file(file, object.bytes, error));
                debug_test::require_verified_dwarf(file);
            }
        }
    }
}
TEST_CASE("freestanding Linux executables carry verified DWARF", "[debugging][debuginfo]") {
    TempDirectory directory;
    auto source = directory.path() / "skopje.yugo";
    std::string error;
    REQUIRE(write_file(source, std::string(sarajevo_source), error));
    auto executable = directory.path() / "skopje";
    std::ostringstream out, err;
    std::vector<std::string> arguments{"--target", "arm64-linux",       "-g",
                                       "-o",       executable.string(), source.string()};
    if (run_driver(arguments, out, err) != 0) {
        INFO(err.str());
        REQUIRE(err.str().find("E0301") != std::string::npos);
        SKIP("the freestanding Linux runtime or ELF linker is unavailable");
    }
    CHECK_FALSE(std::filesystem::exists(executable.string() + ".dSYM"));
    debug_test::require_verified_dwarf(executable);
    auto table = run_process({YUGO_TEST_DWARFDUMP, "--debug-line", executable.string()}, 60);
    CHECK(table.out.find("skopje.yugo") != std::string::npos);
}
TEST_CASE("line tables cover every statement line", "[debugging][debuginfo]") {
    auto c = debug_test::compile(std::string(sarajevo_source), {}, "sarajevo.yugo");
    REQUIRE(c->ok());
    TempDirectory directory;
    auto binary = debug_test::debug_binary(*c, directory.path(), DebugInfoLevel::Lines);
    auto table = run_process(
        {YUGO_TEST_DWARFDUMP, "--debug-line", debug_test::dwarf_file(binary).string()}, 60);
    REQUIRE(table.ok());
    std::set<uint32_t> rows;
    std::istringstream lines(table.out);
    for (std::string line; std::getline(lines, line);) {
        if (line.starts_with("0x")) {
            std::istringstream fields(line);
            std::string address;
            uint32_t number = 0;
            fields >> address >> number;
            rows.insert(number);
        }
    }
    for (uint32_t statement : {12u, 13u, 14u, 15u, 18u, 19u, 20u, 21u, 24u, 25u}) {
        INFO(statement);
        CHECK(rows.contains(statement));
    }
    debug_test::require_verified_dwarf(debug_test::dwarf_file(binary));
}
#endif
TEST_CASE("the CLI selects debug information by profile and flag", "[debugging][debuginfo]") {
    TempDirectory directory;
    auto source = directory.path() / "izmir.yugo";
    std::string error;
    REQUIRE(write_file(source, "func main() -> Int {\n    let kordon = 67\n    return kordon\n}\n",
                       error));
    auto run = [&](std::vector<std::string> arguments) {
        std::ostringstream out, err;
        arguments.push_back(source.string());
        int status = run_driver(arguments, out, err);
        return std::make_pair(status, err.str());
    };
    auto executable = (directory.path() / "izmir").string();
    bool apple = host_operating_system() == OperatingSystem::MacOS;
    CHECK(run({"-o", executable}).first == 0);
    CHECK(std::filesystem::exists(executable + ".dSYM") == apple);
    std::filesystem::remove_all(executable + ".dSYM");
    CHECK(run({"--profile=release", "-o", executable}).first == 0);
    CHECK_FALSE(std::filesystem::exists(executable + ".dSYM"));
    CHECK(run({"-g0", "-o", executable}).first == 0);
    CHECK_FALSE(std::filesystem::exists(executable + ".dSYM"));
    CHECK(run({"--profile=release", "-g=lines", "-o", executable}).first == 0);
    CHECK(std::filesystem::exists(executable + ".dSYM") == apple);
    auto bad = run({"-g=verbose", "-o", executable});
    CHECK(bad.first == 1);
    CHECK(bad.second.find("E0001") != std::string::npos);
    CHECK(run({"--run"}).first == 67);
    if (apple) {
        auto missing = run({"-g", "--dsymutil", "/nonexistent/dsymutil", "-o", executable});
        CHECK(missing.first == 1);
        CHECK(missing.second.find("E0303") != std::string::npos);
    }
    std::ostringstream out, err;
    std::vector<std::string> arguments{"-g", "--emit-llvm", source.string()};
    CHECK(run_driver(arguments, out, err) == 0);
    CHECK(out.str().find("DILocalVariable(name: \"kordon\"") != std::string::npos);
}
#ifdef YUGO_TEST_LLDB
TEST_CASE("lldb stops at source lines and shows Yugo values", "[debugging][debuginfo][lldb]") {
    auto c = debug_test::compile(std::string(sarajevo_source), {}, "sarajevo.yugo");
    REQUIRE(c->ok());
    TempDirectory directory;
    auto binary = debug_test::debug_binary(*c, directory.path());
    auto session = debug_test::lldb_session(binary, {"b sarajevo.yugo:20", "run", "frame variable",
                                                     "bt", "next", "frame info", "b sarajevo",
                                                     "breakpoint list", "continue"});
    if (!session) {
        SKIP("this host cannot launch processes under LLDB");
    }
    const auto& out = session->out;
    INFO(out + session->err);
    CHECK(out.find("stop reason = breakpoint 1.1") != std::string::npos);
    CHECK(out.find("(i64) bascarsija = 60") != std::string::npos);
    CHECK(out.find("(i64) total = 67") != std::string::npos);
    CHECK(out.find("(Main::Kahve) order = .turkish(7)") != std::string::npos);
    CHECK(out.find("(Optional<i64>) optional = .some(2)") != std::string::npos);
    CHECK(out.find("(Shared<Main.Sofra>) shared = ") != std::string::npos);
    CHECK(out.find("strong=1 weak=1") != std::string::npos);
    CHECK(out.find("name = \"ohrid\"") != std::string::npos);
    CHECK(out.find("sarajevo(order=") != std::string::npos);
    CHECK(out.find("at sarajevo.yugo:25") != std::string::npos);
    CHECK(out.find("sarajevo.yugo:21") != std::string::npos);
    CHECK(out.find("67") != std::string::npos);
}
TEST_CASE("lldb shows niche optionals as their cases", "[debugging][debuginfo][lldb]") {
    auto c = debug_test::compile(
        "import core\nstruct Sofra { let dishes: Int }\n"
        "func ohrid(_ n: Int) -> Int {\n"
        "    let present: Optional<Shared<Sofra>> = .some(core.shared(Sofra(dishes: n)))\n"
        "    let absent: Optional<Shared<Sofra>> = .none\n"
        "    print(n)\n"
        "    return n\n}\n"
        "func main() -> Int {\n    return ohrid(67)\n}\n",
        {}, "ohrid.yugo");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto full = llvm_ir(*c, DebugInfoLevel::Full);
    CHECK(full.find("DW_TAG_union_type, name: \"Optional<Shared<Main.Sofra>>\"") !=
          std::string::npos);
    CHECK(full.find("name: \"Optional<Shared<Main.Sofra>>.Niche\"") != std::string::npos);
    TempDirectory directory;
    auto binary = debug_test::debug_binary(*c, directory.path());
    auto session = debug_test::lldb_session(binary, {"b ohrid.yugo:6", "run", "frame variable"});
    if (!session) {
        SKIP("this host cannot launch processes under LLDB");
    }
    const auto& out = session->out;
    INFO(out + session->err);
    CHECK(out.find("present = .some(strong=1 weak=1)") != std::string::npos);
    CHECK(out.find("absent = .none") != std::string::npos);
}

TEST_CASE("lldb reads storage tails including aligned and zero-sized elements",
          "[debugging][debuginfo][lldb][storage-layout]") {
    const std::string ohrid_source = R"(import builtin
@align(64) struct Kotor { let marker: Int }
struct Prazno {}
func main() -> Int {
    let ankara = builtin.system_allocator()
    guard case .some(var nis) = builtin.storage_allocate<Int>(3, ankara) else { return 1 }
    guard case .some(var mostar) = builtin.storage_allocate<Kotor>(3, ankara) else { return 2 }
    guard case .some(var prazno) = builtin.storage_allocate<Prazno>(3, ankara) else { return 3 }
    for edirne in [60, 67] {
        guard case .ok(_) = builtin.storage_append<Int>(&nis, edirne) else { return 4 }
        guard case .ok(_) = builtin.storage_append<Kotor>(&mostar, Kotor(marker: edirne)) else { return 5 }
        guard case .ok(_) = builtin.storage_append<Prazno>(&prazno, Prazno()) else { return 6 }
    }
    let skopje = builtin.storage_pop_front<Int>(&nis)
    let bursa = builtin.storage_pop_front<Kotor>(&mostar)
    print(67)
    return builtin.storage_count<Int>(nis) + builtin.storage_count<Kotor>(mostar) + builtin.storage_count<Prazno>(prazno) + 63
}
)";
    auto c = debug_test::compile(ohrid_source, {}, "storage-tail.yugo");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto ir = llvm_ir(*c, DebugInfoLevel::Full);
    CHECK(ir.find("name: \"elements\"") != std::string::npos);
    CHECK(ir.find("DISubrange(count: 0") != std::string::npos);
    TempDirectory directory;
    auto binary = debug_test::debug_binary(*c, directory.path());
    auto session = debug_test::lldb_session(
        binary,
        {"b storage-tail.yugo:16", "run", "frame variable nis mostar prazno",
         "script f = "
         "lldb.debugger.GetSelectedTarget().GetProcess().GetSelectedThread().GetSelectedFrame(); "
         "n = f.FindVariable('nis'); m = f.FindVariable('mostar'); p = f.FindVariable('prazno'); "
         "print('STORAGE_VALUES', n.GetChildAtIndex(0).GetValueAsSigned(), "
         "m.GetChildAtIndex(0).GetChildMemberWithName('marker').GetValueAsSigned(), "
         "p.GetNumChildren())"});
    if (!session) {
        SKIP("this host cannot launch processes under LLDB");
    }
    INFO(session->out + session->err);
    CHECK(session->ok());
    CHECK(session->out.find("STORAGE_VALUES 67 67 2") != std::string::npos);
}
TEST_CASE("lldb stops before runtime traps with yugo-traps", "[debugging][debuginfo][lldb]") {
    auto c = debug_test::compile(
        "func divide(_ lake: Int, _ depth: Int) -> Int {\n    return lake / depth\n}\n"
        "func main() -> Int {\n    return divide(67, 0)\n}\n",
        {}, "ohrid.yugo");
    REQUIRE(c->ok());
    TempDirectory directory;
    auto binary = debug_test::debug_binary(*c, directory.path());
    auto session = debug_test::lldb_session(binary, {"yugo-traps", "run", "bt"});
    if (!session) {
        SKIP("this host cannot launch processes under LLDB");
    }
    INFO(session->out + session->err);
    CHECK(session->out.find("_yugo_rt_trap") != std::string::npos);
    CHECK(session->out.find("divide(lake=67, depth=0) at ohrid.yugo:2") != std::string::npos);
}
#endif
#endif
