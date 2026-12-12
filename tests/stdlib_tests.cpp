#include "collection_support.h"
#include "yugo/test_runner.h"
#include "yugo/token.h"
#include <catch2/catch_test_macros.hpp>
#include <sstream>

using namespace yugo;

namespace {
std::vector<std::string> tested_modules() {
    std::vector<std::string> modules;
    for (const auto& entry : std::filesystem::directory_iterator(YUGO_TEST_STDLIB)) {
        if (entry.is_directory() && std::filesystem::is_directory(entry.path() / "tests")) {
            modules.push_back(entry.path().filename().string());
        }
    }
    std::sort(modules.begin(), modules.end());
    return modules;
}
std::vector<SourceInput> test_sources(const std::string& module) {
    auto directory = std::filesystem::path(YUGO_TEST_STDLIB) / module / "tests";
    if (!std::filesystem::is_directory(directory)) {
        return {};
    }
    std::vector<std::filesystem::path> paths;
    for (const auto& entry : std::filesystem::directory_iterator(directory)) {
        if (entry.path().extension() == ".yugo") {
            paths.push_back(entry.path());
        }
    }
    std::sort(paths.begin(), paths.end());
    std::vector<SourceInput> inputs;
    for (const auto& path : paths) {
        std::string error;
        auto contents = read_file(path, error);
        INFO(error);
        REQUIRE(contents);
        inputs.push_back({path.string(), std::move(*contents)});
    }
    return inputs;
}
bool needs_metal(const std::string& module) {
    return module == "gpu" || module == "metal" || module == "tile";
}
std::unique_ptr<Compilation> test_build(const std::string& module, Profile profile, TestMode mode) {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.test = true;
    options.gpu_is_simulator = mode == TestMode::Interpreter;
    options.profile = profile;
    if (needs_metal(module)) {
        // The simulator needs the same subgroup/matrix profile as these Metal tests.
        options.target.triple = "arm64-macos";
        options.devices.emplace_back("metal3.1");
    }
    return compile_for_host(test_sources(module), options);
}
void run_suite(Compilation& c, const TestRunOptions& options) {
    std::ostringstream report;
    int status = run_test_command(c, options, false, false, report);
    INFO(report.str());
    INFO(c.diagnostics.render_text(c.sources));
    CHECK(status == 0);
}

bool belgrade_snake(std::string_view name) {
    return !name.empty() && std::all_of(name.begin(), name.end(), [](char ch) {
        return (ch >= 'a' && ch <= 'z') || (ch >= '0' && ch <= '9') || ch == '_';
    });
}
bool sarajevo_pascal(std::string_view name) {
    if (name.empty() || name.front() < 'A' || name.front() > 'Z') {
        return false;
    }
    bool previous_upper = false;
    for (char ch : name) {
        bool upper = ch >= 'A' && ch <= 'Z';
        if ((upper && previous_upper) ||
            !(upper || (ch >= 'a' && ch <= 'z') || (ch >= '0' && ch <= '9'))) {
            return false;
        }
        previous_upper = upper;
    }
    return true;
}
void ankara_names(const SourceInput& input) {
    Sources sources;
    Atoms atoms;
    Ast ast;
    Diagnostics diagnostics;
    auto file = sources.add(input.name, input.text);
    auto tokens = lex(file, sources, atoms, diagnostics);
    parse(tokens, sources, atoms, ast, diagnostics);
    INFO(input.name);
    INFO(diagnostics.render_text(sources));
    REQUIRE_FALSE(diagnostics.has_errors());
    std::vector<std::string> violations;
    for (uint32_t i = 1; i < ast.size(); ++i) {
        const auto& node = ast[NodeId{i}];
        auto name = atoms.get(node.name);
        bool value = false, type = false;
        switch (node.kind) {
        case NodeKind::Function:
        case NodeKind::Field:
        case NodeKind::EnumCase:
        case NodeKind::Parameter:
        case NodeKind::Constant:
        case NodeKind::Binding:
        case NodeKind::PatternBinding:
        case NodeKind::Global:
        case NodeKind::Capture:
        case NodeKind::Attribute:
        case NodeKind::AttributeDeclaration:
        case NodeKind::Directive:
            value = true;
            break;
        case NodeKind::Struct:
        case NodeKind::Enum:
        case NodeKind::Protocol:
        case NodeKind::AssociatedType:
        case NodeKind::AssociatedBinding:
            type = true;
            break;
        default:
            break;
        }
        if (!name.empty() &&
            ((value && !belgrade_snake(name)) || (type && !sarajevo_pascal(name)) ||
             (node.kind == NodeKind::Field && (node.modifiers & Private) &&
              !name.ends_with('_')))) {
            violations.push_back(std::string(name) + " at " +
                                 std::to_string(sources.position(node.span).line));
        }
        if (node.kind == NodeKind::Parameter && node.label &&
            !belgrade_snake(atoms.get(node.label))) {
            violations.emplace_back(atoms.get(node.label));
        }
    }
    std::ostringstream report;
    for (const auto& violation : violations) {
        report << violation << '\n';
    }
    INFO(report.str());
    CHECK(violations.empty());
}
}

TEST_CASE("standard library declarations follow the naming convention", "[stdlib-naming]") {
    for (const auto& entry : std::filesystem::recursive_directory_iterator(YUGO_TEST_STDLIB)) {
        if (entry.path().extension() != ".yugo") {
            continue;
        }
        std::string error;
        auto text = read_file(entry.path(), error);
        REQUIRE(text);
        ankara_names({entry.path().string(), *text});
    }
    auto belgrade = collection_test::compile_source("import target\nimport raw\n");
    INFO(belgrade->diagnostics.render_text(belgrade->sources));
    REQUIRE(belgrade->ok());
    for (uint32_t i = 1; i <= belgrade->sources.size(); ++i) {
        const auto& file = belgrade->sources.file(FileId{i});
        if (file.name.starts_with("<Yugo/")) {
            ankara_names({file.name, file.text});
        }
    }
}

TEST_CASE("Yugo source names remain case sensitive without a style restriction",
          "[stdlib-naming]") {
    auto belgrade = collection_test::compile_source(R"(
attribute BalkanTag()
@BalkanTag struct Beograd { let broj: Int }
func sarajevoValue() -> Int { return Beograd(broj: 67).broj }
func sarajevo_value() -> Int { return 0 }
func main() -> Int { return sarajevoValue() + sarajevo_value() }
)");
    INFO(belgrade->diagnostics.render_text(belgrade->sources));
    REQUIRE(belgrade->ok());
    CHECK(mir::interpret(belgrade->module).result == 67);
}

TEST_CASE("canonical source names reach builtin and protocol implementations", "[stdlib-naming]") {
    collection_test::execute(R"(
import core
import builtin
import raw
import target
import system

@must_use func sarajevo_value<T: core.Integer>(_ beograd: T) -> T {
    return beograd + 7
}
enum Bosporus: Int, core.Equatable { case istanbul = 67 }
struct Edirne<const N: Int> { let values: [Int; N] }
func main() -> Int {
    let ankara = builtin.system_allocator()
    let beograd = core.try_buffer<Int>(capacity: 1, allocator: ankara)
    assert(core.is_some(beograd))
    drop(beograd)
    var bursa = core.buffer<Int>(capacity: 1)
    bursa.append(60)
    bursa[0] = sarajevo_value(bursa[0])
    let mostar = bursa.mutable_span()
    assert(mostar[0] == 67)
    assert(Int.bit_width == target.pointer_bits)
    assert(#type_name(system.OsClock) == "OsClock")
    assert(#kind(Manual<Int>) == "manual_storage")
    assert(#field_name(system.Error, 1) == "native_code")
    assert(raw.offset_of<system.Error>("native_code") == #field_offset(system.Error, 1))
    let skopje = system.Error(kind: .would_block, native_code: 67)
    assert(skopje.native_code == 67)
    assert(Bosporus.istanbul.raw_value() == 67)
    assert(Bosporus.from_raw_value(67) == .some(.istanbul))
    assert(Bosporus.all_cases()[0] == .istanbul)
    let edirne = Edirne<1>(values: [67])
    return edirne.values[0]
}
)");
}

TEST_CASE("old library and language spellings have ordinary source diagnostics",
          "[stdlib-naming][diagnostics]") {
    for (const auto& source :
         {"import core\nfunc main() { _ = core.systemAllocator() }",
          "import builtin\nfunc main() { _ = builtin.systemAllocator() }",
          "import target\nfunc main() { _ = target.pointerBits }",
          "import system\nfunc bursa(_ value: system.OSClock) {}",
          "import core\nfunc main() { var bursa = core.buffer<Int>(capacity: 0); "
          "_ = bursa.mutableSpan() }",
          "import system\nfunc main() { _ = system.Error(kind: .other, nativeCode: 0) }",
          "import system\nfunc main() { let bursa: system.ErrorKind = .wouldBlock }",
          "@mustUse func bursa() -> Int { return 67 }", "const bursa = #fieldType((Int, Int), 0)",
          "enum Bursa: Int { case istanbul }\nconst edirne = Bursa.allCases()"}) {
        INFO(source);
        auto bursa = collection_test::compile_source(source);
        INFO(bursa->diagnostics.render_text(bursa->sources));
        REQUIRE_FALSE(bursa->ok());
        bool source_error = false;
        for (const auto& diagnostic : bursa->diagnostics.all()) {
            CHECK(diagnostic.code != "E0901");
            if (diagnostic.severity == Severity::Error) {
                CHECK(diagnostic.span.file);
                CHECK(diagnostic.span.end > diagnostic.span.begin);
                source_error |=
                    bursa->sources.file(diagnostic.span.file).name == "balkan-collections.yugo";
            }
        }
        CHECK(source_error);
        CHECK(bursa->diagnostics.render_json(bursa->sources).find("\"code\"") != std::string::npos);
    }
}

TEST_CASE("every standard module has Yugo tests", "[stdlib-tests]") {
    for (const auto& entry : std::filesystem::directory_iterator(YUGO_TEST_STDLIB)) {
        bool module = false;
        if (entry.is_directory()) {
            for (const auto& file : std::filesystem::directory_iterator(entry.path())) {
                module = module || file.path().extension() == ".yugo";
            }
        }
        if (module) {
            INFO(entry.path().filename().string());
            CHECK_FALSE(test_sources(entry.path().filename().string()).empty());
        }
    }
}

TEST_CASE("the standard library's Yugo tests pass in the interpreter", "[stdlib-tests]") {
    for (const auto& module : tested_modules()) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            DYNAMIC_SECTION(module << (profile == Profile::Debug ? " debug" : " release")) {
                auto c = test_build(module, profile, TestMode::Interpreter);
                INFO(c->diagnostics.render_text(c->sources));
                REQUIRE(c->ok());
                TestRunOptions options;
                options.mode = TestMode::Interpreter;
                options.fail_on_leaks = true;
                run_suite(*c, options);
            }
        }
    }
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("the standard library's Yugo tests pass natively", "[stdlib-tests][native]") {
    for (const auto& module : tested_modules()) {
        for (auto [profile, optimization] :
             {std::pair{Profile::Debug, 0u}, std::pair{Profile::Release, 2u}}) {
#ifndef __APPLE__
            if (needs_metal(module)) {
                continue;
            }
#endif
            DYNAMIC_SECTION(module << " O" << optimization) {
                auto c = test_build(module, profile, TestMode::Native);
                INFO(c->diagnostics.render_text(c->sources));
                REQUIRE(c->ok());
                TestRunOptions options;
                options.build.backend.optimization = optimization;
                options.build.backend.debug_info = DebugInfoLevel::Lines;
                options.build.runtime = YUGO_TEST_RUNTIME;
                run_suite(*c, options);
            }
        }
    }
}
#endif
