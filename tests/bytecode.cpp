#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>
#include <random>

using namespace yugo;

namespace {
const auto root = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();

std::string source_file(const std::filesystem::path& path) {
    std::string error;
    auto source = read_file(path, error);
    INFO(error);
    REQUIRE(source);
    return *source;
}
CompileOptions bytecode_options(Profile profile, bool checking) {
    CompileOptions options;
    options.profile = profile;
    options.borrow_check = checking;
    options.load_module = [](std::string_view name) -> ModuleLoadResult {
        std::filesystem::path directory;
        if (name == "core" || name == "text" || name == "io" || name == "system" || name == "raw" ||
            name == "sync") {
            directory = root / "stdlib" / name;
        } else if (name == "Bytecode") {
            directory = root / "examples/lib/Bytecode";
        } else {
            return {{}, "unexpected workload module"};
        }
        std::vector<std::filesystem::path> paths;
        for (auto& entry : std::filesystem::directory_iterator(directory)) {
            if (entry.path().extension() == ".yugo") {
                paths.push_back(entry.path());
            }
        }
        std::sort(paths.begin(), paths.end());
        if (name == "Bytecode") {
            paths.push_back(root / "tests/fixtures/bytecode_malformed.yugo");
        }
        ModuleLoadResult result;
        for (auto& path : paths) {
            auto text = read_file(path, result.error);
            if (!text) {
                break;
            }
            result.files.push_back({path.string(), *text});
        }
        return result;
    };
    return options;
}
std::string bytes(std::string_view input) {
    static constexpr char hex[] = "0123456789ABCDEF";
    std::string result = "let source = b\"";
    for (unsigned char byte : input) {
        result += "\\x";
        result += hex[byte >> 4];
        result += hex[byte & 15];
    }
    return result + "\"\n";
}
std::string view(std::string_view) {
    return "core.static_bytes(source)";
}
void interpret_workload(Compilation& c, std::string_view expected) {
    auto run = mir::interpret(c.module, {}, 200000000);
    INFO(run.error);
    INFO(run.output);
    if (run.trap_span.file) {
        INFO(c.sources.file(run.trap_span.file).name);
        INFO(run.trap_span.begin);
    }
    REQUIRE(run.ok());
    CHECK(run.result == 0);
    CHECK(run.output == expected);
}
#ifdef YUGO_HAS_LLVM
void native_binary(Compilation& c, unsigned optimization, const std::filesystem::path& binary) {
    auto emitted =
        emit_llvm(c.module, c.sources, c.diagnostics, {OutputKind::Object, optimization, true});
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(emitted.success);
    auto object = binary;
    object += ".o";
    std::string error;
    REQUIRE(write_file(object, emitted.bytes, error));
    auto linked =
        run_process({"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()}, 60);
    INFO(linked.error);
    INFO(linked.err);
    REQUIRE(linked.ok());
}
void execute_native(Compilation& c, unsigned optimization, std::string_view expected) {
    TempDirectory directory;
    auto binary = directory.path() / "bytecode-tests";
    native_binary(c, optimization, binary);
    auto run = run_process({binary.string()}, 60);
    INFO(run.error);
    INFO(run.err);
    INFO(run.out);
    REQUIRE(run.ok());
    CHECK(run.out == expected);
}
#endif
}

TEST_CASE("bytecode programs diagnostics and cleanup agree across checking and arithmetic modes",
          "[bytecode][acceptance]") {
    std::vector<std::pair<std::string, int64_t>> valid{
        {"", 0},
        {"// comment at EOF", 0},
        {"return 60 + 7;", 67},
        {"return 2 + 5 * 13;", 67},
        {"return (2 + 5) * 13;", 91},
        {"return 90 - 20 - 3;", 67},
        {"return 100 / 5 / 2;", 10},
        {"return -17 % 5;", -2},
        {"return --67;", 67},
        {"return !0 + !67;", 1},
        {"return 1 + 2 < 4 == 1;", 1},
        {"return (2 != 3) + (2 <= 2) + (3 >= 2) + (4 > 2) + (1 == 1);", 5},
        {"return +67;", 67},
        {"let letdown = 60; let _x2 = 7; return letdown + _x2;", 67},
        {"let x = 60; if (1) { let x = x + 7; return x; } return 0;", 67},
        {"let x = 67; if (0) { x = 1; } return x;", 67},
        {"if (0) { return 1; } else { return 67; }", 67},
        {"if (-1) { return 67; }", 67},
        {"let x = 0; while (x < 10) { x = x + 1; if (x == 7) { return 67; } }", 67},
        {"let x = 0; while (0) { x = 7; } return x;", 0},
        {"let x = 0; let n = 0; while (n < 3) { let j = 0; while (j < 2) {"
         " x = x + 1; j = j + 1; } n = n + 1; } return x;",
         6},
        {"let x = 1;\r\n// line two\r\n x = 67; return x;", 67},
        {"return 67; return 1 / 0;", 67},
        {"return -9223372036854775807 - 1;", INT64_MIN},
        {"return 9223372036854775807;", INT64_MAX},
        {source_file(root / "examples/bytecode/sum.bc"), 67},
    };
    std::mt19937 random(67);
    for (unsigned sample = 0; sample < 24; ++sample) {
        int64_t a = static_cast<int>(random() % 135) - 67;
        int64_t b = static_cast<int>(random() % 135) - 67;
        int64_t c = static_cast<int>(random() % 17) + 1;
        std::string text = "return (" + std::to_string(a) + " + " + std::to_string(b) + ") * " +
                           std::to_string(c) + " - " + std::to_string(a) + ";";
        valid.push_back({text, (a + b) * c - a});
    }
    struct ErrorCase {
        std::string source;
        int code;
        size_t start, end;
    };
    std::vector<ErrorCase> errors{
        {"return @;", 1001, 7, 8},
        {"return 9223372036854775808;", 1002, 7, 26},
        {"let x = ;", 1003, 8, 9},
        {"let 67 = 1;", 1004, 4, 6},
        {"let x 67;", 1005, 6, 8},
        {"return 67", 1006, 9, 9},
        {"return (67;", 1007, 10, 11},
        {"if (1) return 67;", 1008, 7, 13},
        {"if (1) { return 67;", 1009, 19, 19},
        {"return unknown;", 1010, 7, 14},
        {"let x = 1; let x = 2;", 1011, 15, 16},
        {"67;", 1012, 0, 2},
        {"while 1 { return 67; }", 1013, 6, 7},
        {"if (1) { let x = 67; } return x;", 1010, 30, 31},
        {"let x = x;", 1010, 8, 9},
        {"return 67; @", 1001, 11, 12},
        {"// comment\r\nreturn @;", 1001, 19, 20},
        {"return 1 / 0;", 2002, 9, 10},
        {"return 1 % 0;", 2002, 9, 10},
        {"return 9223372036854775807 + 1;", 2001, 27, 28},
        {"return (-9223372036854775807 - 1) / -1;", 2001, 34, 35},
        {"return (-9223372036854775807 - 1) % -1;", 2001, 34, 35},
        {"return -(-9223372036854775807 - 1);", 2001, 7, 8},
        {"return 9223372036854775807 * 2;", 2001, 27, 28},
        {"return (-9223372036854775807 - 1) - 1;", 2001, 34, 35},
    };
    const auto nested = "return " + std::string(70, '(') + "67" + std::string(70, ')') + ";";
    errors.push_back({nested, 1102, 71, 72});
    auto harness = source_file(root / "tests/fixtures/bytecode_harness.yugo");
    std::string generated, main = "func main() {\n", output;
    unsigned ordinal = 0;
    auto add = [&](const std::string& input, const std::string& body) {
        auto name = "sample" + std::to_string(ordinal++);
        generated += "func " + name + "() {\n" + bytes(input) + body + "\n}\n";
        main += name + "()\n";
    };
    for (auto& [input, expected] : valid) {
        add(input, "expect_value(" + view(input) + ", " + std::to_string(expected) + ")");
    }
    for (auto& test : errors) {
        INFO(test.source);
        REQUIRE(test.end <= test.source.size());
        size_t line = 1, column = 1;
        for (size_t i = 0; i < test.start; ++i) {
            if (test.source[i] == '\n') {
                ++line;
                column = 1;
            } else {
                ++column;
            }
        }
        add(test.source,
            std::string(test.code >= 2000 ? "expect_runtime_error(" : "expect_compile_error(") +
                view(test.source) + ", " + std::to_string(test.code) + ", " +
                std::to_string(test.start) + ", " + std::to_string(test.end) + ", " +
                std::to_string(line) + ", " + std::to_string(column) + ")");
        output += std::to_string(test.code) + "\n";
    }
    const std::string seed = "let x = 7; while (x < 10) { x = x + 1; } return x;";
    for (unsigned i = 0; i < 32; ++i) {
        auto input = seed;
        auto position = random() % input.size();
        if (i % 3 == 0) {
            input.erase(position, 1);
        } else if (i % 3 == 1) {
            input[position] = static_cast<char>(random() % 256);
        } else {
            input.insert(position, 1, static_cast<char>(random() % 128));
        }
        add(input, "expect_bounded(" + view(input) + ")");
    }
    generated += "func owned_program(_ allocator: borrowing Allocator) -> "
                 "Result<Bytecode.Program, Bytecode.Diagnostic> {\n" +
                 bytes("return 67;") + "return Bytecode.compile(" + view("return 67;") +
                 ", allocator: allocator)\n}\n";
    main += R"(
    allocation_failures()
    let allocator = core.system_allocator()
    switch owned_program(allocator) {
    case .err(let error): assert(false)
    case .ok(let program):
        switch Bytecode.run(program, fuel: 100, allocator: allocator) {
        case .err(let error): assert(false)
        case .ok(let value): assert(value == 67)
        }
        switch Bytecode.run(program, fuel: 0, allocator: allocator) {
        case .ok(let value): assert(false)
        case .err(let error): assert(error.code == 2003)
        }
    }
    let arena = core.arena(capacity: 65536)
    let scratch = core.arena_allocator(arena)
    for sample in 0..<17 {
        if sample == 13 || sample == 14 { continue }
        Bytecode.test_malformed(sample, scratch)
        assert(core.reset_arena(arena))
    }
    print(67)
}
)";
    output += "67\n";
    for (auto profile : {Profile::Debug, Profile::Release}) {
        for (bool checking : {true, false}) {
            CAPTURE(profile, checking);
            auto c = compile_for_host({{"bytecode-tests.yugo", harness + generated + main}},
                                      bytecode_options(profile, checking));
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            interpret_workload(*c, output);
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                execute_native(*c, optimization, output);
            }
#endif
        }
    }
}

TEST_CASE("bytecode limits reject oversized source tokens and unbounded VM work", "[bytecode]") {
    auto source = source_file(root / "tests/fixtures/bytecode_harness.yugo") + R"(
func main() {
    parser_limits()
    let arena = core.arena(capacity: 262144)
    let allocator = core.arena_allocator(arena)
    Bytecode.test_malformed(13, allocator)
    assert(core.reset_arena(arena))
    Bytecode.test_malformed(14, allocator)
    assert(core.reset_arena(arena))
    print(67)
}
)";
    auto c = compile_for_host({{"bytecode-limits.yugo", source}},
                              bytecode_options(Profile::Debug, true));
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
#ifdef YUGO_HAS_LLVM
    execute_native(*c, 2, "67\n");
#else
    interpret_workload(*c, "67\n");
#endif
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("bytecode CLI reads stdin and emits located diagnostics", "[bytecode][native]") {
    auto path = root / "examples/bytecode_cli.yugo";
    auto c = compile_for_host({{path.string(), source_file(path)}},
                              bytecode_options(Profile::Debug, true));
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    TempDirectory directory;
    auto runner_source = directory.path() / "stdin.c";
    auto runner = directory.path() / "stdin";
    std::string error;
    REQUIRE(write_file(runner_source, R"(
#include <stdio.h>
#include <unistd.h>
int main(int argc, char **argv) {
    if (argc != 3 || !freopen(argv[1], "rb", stdin)) return 120;
    execl(argv[2], argv[2], (char *)0);
    return 121;
}
)",
                       error));
    auto linked = run_process({"/usr/bin/cc", runner_source.string(), "-o", runner.string()});
    INFO(linked.err);
    REQUIRE(linked.ok());
    struct Case {
        std::string input;
        int status;
        std::string output;
    };
    const std::vector<Case> cases{
        {source_file(root / "examples/bytecode/sum.bc"), 0, "67\n"},
        {"", 0, "0\n"},
        {"return 1 / 0;", 1, "1:10 [9,10) BC2002: division by zero\n"},
        {"let x = ;", 1, "1:9 [8,9) BC1003: expected an expression\n"},
        {"// hello\nreturn missing;", 1,
         "2:8 [16,23) BC1010: unknown variable; declare it before use\n"},
        {std::string(65537, ' '), 1, "BC1100: source exceeds 65536 bytes\n"},
        {"while (1) {}", 1, "1:1 [0,5) BC2003: execution instruction limit exceeded\n"},
    };
    for (unsigned optimization : {0u, 2u}) {
        auto binary = directory.path() / "bytecode";
        native_binary(*c, optimization, binary);
        for (const auto& test : cases) {
            auto input = directory.path() / "input.bc";
            REQUIRE(write_file(input, test.input, error));
            auto run = run_process({runner.string(), input.string(), binary.string()}, 30);
            INFO(run.error);
            INFO(run.err);
            INFO(run.out);
            CHECK_FALSE(run.timed_out);
            CHECK(run.error.empty());
            CHECK(run.signal == 0);
            CHECK(run.exit_code == test.status);
            CHECK(run.out == (test.status == 0 ? test.output : ""));
            CHECK(run.err == (test.status == 0 ? "" : test.output));
        }
    }
}
#endif
