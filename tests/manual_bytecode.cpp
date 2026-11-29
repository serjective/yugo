#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>
#include <set>

using namespace yugo;
namespace {
const auto root = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
std::string manual_source(const std::filesystem::path& path) {
    std::string error;
    auto source = read_file(path, error);
    INFO(error);
    REQUIRE(source);
    return *source;
}
std::string source_quote(std::string_view text) {
    std::string result = "\"";
    for (char byte : text) {
        switch (byte) {
        case '\n':
            result += "\\n";
            break;
        case '\r':
            result += "\\r";
            break;
        case '\t':
            result += "\\t";
            break;
        case '\\':
            result += "\\\\";
            break;
        case '"':
            result += "\\\"";
            break;
        default:
            result += byte;
            break;
        }
    }
    return result + "\"";
}
CompileOptions manual_options(Profile profile = Profile::Debug, bool checking = true) {
    CompileOptions options;
    options.profile = profile;
    options.borrow_check = checking;
    options.load_module = [](std::string_view name) -> ModuleLoadResult {
        auto directory = name == "raw" ? root / "stdlib/raw" : root / "examples/lib/ManualBytecode";
        if (name != "raw" && name != "ManualBytecode") {
            return {{}, "unexpected module"};
        }
        std::vector<std::filesystem::path> paths;
        for (auto& entry : std::filesystem::directory_iterator(directory)) {
            if (entry.path().extension() == ".yugo") {
                paths.push_back(entry.path());
            }
        }
        std::sort(paths.begin(), paths.end());
        ModuleLoadResult result;
        for (auto& path : paths) {
            auto source = read_file(path, result.error);
            if (!source) {
                break;
            }
            result.files.push_back({path.string(), *source});
        }
        return result;
    };
    return options;
}
#ifdef YUGO_HAS_LLVM
void manual_binary(Compilation& c, unsigned optimization, const std::filesystem::path& binary) {
    auto output =
        emit_llvm(c.module, c.sources, c.diagnostics, {OutputKind::Object, optimization, true});
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(output.success);
    auto object = binary;
    object += ".o";
    std::string error;
    REQUIRE(write_file(object, output.bytes, error));
    auto linked =
        run_process({"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
    INFO(linked.err);
    REQUIRE(linked.ok());
}
#endif
void no_managed_ownership(Compilation& c) {
    std::set<uint32_t> reachable;
    std::vector<uint32_t> pending{c.module.main.value};
    while (!pending.empty()) {
        auto id = pending.back();
        pending.pop_back();
        if (!reachable.insert(id).second) {
            continue;
        }
        const auto& function = c.module.functions[id];
        INFO(function.name);
        for (auto local : function.locals) {
            if (local.type) {
                CHECK_FALSE(c.module.types.needs_drop(local.type));
            }
        }
        for (auto& block : function.blocks) {
            for (auto& in : block.instructions) {
                if (in.callee) {
                    pending.push_back(in.callee.value);
                }
                CHECK_FALSE(
                    (in.op >= mir::Op::SystemAllocator && in.op <= mir::Op::OwnerTakeUnique));
                if (in.op == mir::Op::Raw) {
                    CHECK(in.raw != cfg::RawOp::AllocatorBorrow);
                    CHECK(in.raw != cfg::RawOp::AllocatorAllocate);
                    CHECK(in.raw != cfg::RawOp::AllocatorDeallocate);
                }
            }
        }
    }
#ifdef YUGO_HAS_LLVM
    auto ir = emit_llvm(c.module, c.sources, c.diagnostics, {OutputKind::LLVM, 0, true});
    REQUIRE(ir.success);
    for (auto id : reachable) {
        const auto& function = c.module.functions[id];
        auto needle = "@" + function.symbol + "(";
        size_t start = 0;
        for (;;) {
            start = ir.bytes.find(needle, start);
            REQUIRE(start != std::string::npos);
            auto line = ir.bytes.rfind('\n', start);
            line = line == std::string::npos ? 0 : line + 1;
            if (ir.bytes.compare(line, 7, "define ") == 0) {
                break;
            }
            start += needle.size();
        }
        auto body = ir.bytes.substr(start, ir.bytes.find("\n}", start) - start);
        INFO(function.name);
        CHECK(body.find("_retain") == std::string::npos);
        CHECK(body.find("_release") == std::string::npos);
        CHECK(body.find("_rt_shared_allocate") == std::string::npos);
        CHECK(body.find("_rt_unique_allocate") == std::string::npos);
        CHECK(body.find("_rt_allocator_create") == std::string::npos);
    }
#endif
}
}

TEST_CASE("manual bytecode parser VM and allocation failures work in every profile",
          "[manual-bytecode]") {
    const auto sample = manual_source(root / "examples/manual-bytecode/sum.mbc");
    std::string source = R"(
unsafe module
import raw
import ManualBytecode
struct Budget { var remaining: Int; var live: Int }
func allocate(_ context: UnsafeMutablePointer<Void>, _ size: UInt, _ alignment: UInt) -> UnsafeMutablePointer<Void> {
    let state = raw.from_void<Budget>(context)
    if state.pointee.remaining == 0 { return nil }
    let system = raw.system_allocator()
    let pointer = system.allocate(nil, size, alignment)
    if pointer != nil { state.pointee.remaining -= 1; state.pointee.live += 1 }
    return pointer
}
func deallocate(_ context: UnsafeMutablePointer<Void>, _ pointer: UnsafeMutablePointer<Void>, _ size: UInt, _ alignment: UInt) {
    let state = raw.from_void<Budget>(context)
    state.pointee.live -= 1
    let system = raw.system_allocator()
    system.deallocate(nil, pointer, size, alignment)
}
func check(_ text: StaticString, _ expected: Int, _ error: Int) {
    let allocator = raw.system_allocator()
    let source = raw.Span<u8>(pointer: raw.string_bytes(text), count: raw.string_count(text))
    switch ManualBytecode.compile(source, allocator: allocator) {
    case .err(let failure): assert(failure.code == error)
    case .ok(let code):
        defer { raw.destroy_vector<ManualBytecode.Instruction>(consume code) }
        switch ManualBytecode.run(code.span(), fuel: 2000, allocator: allocator) {
        case .err(let failure): assert(failure.code == error)
        case .ok(let value): assert(error == 0); assert(value == expected)
        }
    }
}
func failures(_ text: StaticString) {
    let source = raw.Span<u8>(pointer: raw.string_bytes(text), count: raw.string_count(text))
    for budget in 0..<10 {
        var state = Budget(remaining: budget, live: 0)
        let allocator = raw.AllocatorRef(context: raw.erase<Budget>(&state), allocate: allocate, deallocate: deallocate)
        switch ManualBytecode.compile(source, allocator: allocator) {
        case .err(let error): assert(error.code == 1)
        case .ok(let code):
            switch ManualBytecode.run(code.span(), fuel: 2000, allocator: allocator) {
            case .err(let error): assert(error.code == 1)
            case .ok(let value): assert(value == 67)
            }
            raw.destroy_vector<ManualBytecode.Instruction>(consume code)
        }
        assert(state.live == 0)
    }
}
func main() -> Int {
)";
    for (auto [text, expected, error] : std::vector<std::tuple<std::string, int64_t, int>>{
             {sample, 67, 0},
             {"push 60 push 7 add ret", 67, 0},
             {"push -9223372036854775808 ret", INT64_MIN, 0},
             {"push 9223372036854775808 ret", 0, 3},
             {"push -9223372036854775809 ret", 0, 3},
             {"", 0, 4},
             {"push", 0, 2},
             {"add ret", 0, 5},
             {"jump nowhere", 0, 2},
             {":again jump again", 0, 6},
             {":x :x ret", 0, 2},
             {"push 1 push 0 div ret", 0, 7},
             {"push -9223372036854775808 push -1 div ret", 0, 7},
             {"load 64 ret", 0, 3},
             {"bogus", 0, 2},
             {"push 7", 0, 4}}) {
        source += "check(" + source_quote(text) + ", " + std::to_string(expected) + ", " +
                  std::to_string(error) + ")\n";
    }
    source += "failures(" + source_quote(sample) + ")\nprint(67)\nreturn 0\n}\n";
    for (auto profile : {Profile::Debug, Profile::Release}) {
        for (bool checking : {true, false}) {
            auto c = compile_for_host({{"manual-bytecode-tests.yugo", source}},
                                      manual_options(profile, checking));
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            no_managed_ownership(*c);
            auto result = mir::interpret(c->module, {}, 20000000);
            INFO(result.error);
            INFO(c->sources.text(result.trap_span));
            REQUIRE(result.ok());
            CHECK(result.result == 0);
            CHECK(result.output == "67\n");
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                TempDirectory directory;
                auto binary = directory.path() / "manual-bytecode";
                manual_binary(*c, optimization, binary);
                auto native = run_process({binary.string()});
                INFO(native.err);
                REQUIRE(native.ok());
                CHECK(native.out == result.output);
            }
#endif
        }
    }
}

TEST_CASE("safe manual bytecode facade ties views to its automatic owner",
          "[manual-bytecode][borrowing]") {
    auto c = compile_for_host({{"facade.yugo", R"(
import ManualBytecode
import builtin
func main() {
    let source: [u8; 11] = [112, 117, 115, 104, 32, 54, 55, 32, 114, 101, 116]
    let view = builtin.read_span<u8, 11>(source)
    switch ManualBytecode.checked_compile(view) {
    case .err(let error): assert(false)
    case .ok(let program):
        let instructions = program.instructions()
        assert(instructions.count == 2)
        switch program.evaluate(fuel: 67) { case .err(let error): assert(false); case .ok(let result): assert(result == 67) }
    }
}
)"}},
                              manual_options());
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
#ifdef YUGO_HAS_LLVM
    for (unsigned optimization : {0u, 2u}) {
        TempDirectory directory;
        auto binary = directory.path() / "safe-facade";
        manual_binary(*c, optimization, binary);
        auto native = run_process({binary.string()});
        INFO(native.err);
        REQUIRE(native.ok());
    }
#endif
    auto bad_source = std::string(R"(
import ManualBytecode
func use(_ program: ManualBytecode.CheckedProgram) {
    let view = program.instructions()
    drop(program)
    print(view[0].opcode)
}
)");
    for (bool checking : {true, false}) {
        auto bad =
            compile_for_host({{"bad.yugo", bad_source}}, manual_options(Profile::Debug, checking));
        INFO(bad->diagnostics.render_text(bad->sources));
        CHECK(bad->ok() == !checking);
    }
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("manual bytecode CLI agrees with its C reference on inputs and mutations",
          "[manual-bytecode][native]") {
    auto path = root / "examples/manual_bytecode.yugo";
    auto c = compile_for_host({{path.string(), manual_source(path)}}, manual_options());
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    TempDirectory directory;
    auto runner_source = directory.path() / "stdin.c";
    auto runner = directory.path() / "stdin";
    auto reference = directory.path() / "reference";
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
    REQUIRE(run_process({"/usr/bin/cc", runner_source.string(), "-o", runner.string()}).ok());
    auto linked = run_process({"/usr/bin/cc", "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror",
                               (root / "examples/manual-bytecode/reference.c").string(), "-o",
                               reference.string()});
    INFO(linked.err);
    REQUIRE(linked.ok());
    const auto sample = manual_source(root / "examples/manual-bytecode/sum.mbc");
    std::vector<std::string> inputs{sample,
                                    "",
                                    "push -9223372036854775808 ret",
                                    "push",
                                    "add ret",
                                    "push 1 push 0 div ret",
                                    "jump missing",
                                    ":x :x ret",
                                    ":x jump x",
                                    "load 64 ret",
                                    "# comment\npush 9223372036854775808 ret",
                                    std::string("push\0ret", 8),
                                    std::string(1048577, ' ')};
    uint32_t random = 67;
    for (unsigned i = 0; i < 40; ++i) {
        auto source = sample;
        random = random * 1664525 + 1013904223;
        auto at = random % source.size();
        if (i % 2) {
            source.erase(at, 1 + i % 7);
        } else {
            source.insert(at, 1, static_cast<char>(i + 32));
        }
        inputs.push_back(std::move(source));
    }
    for (unsigned optimization : {0u, 2u}) {
        auto binary = directory.path() / "manual-bytecode";
        manual_binary(*c, optimization, binary);
        for (const auto& source : inputs) {
            INFO(json_quote(source.substr(0, 400)));
            auto input = directory.path() / "input.mbc";
            REQUIRE(write_file(input, source, error));
            auto expected = run_process({runner.string(), input.string(), reference.string()}, 30);
            auto actual = run_process({runner.string(), input.string(), binary.string()}, 30);
            REQUIRE_FALSE(expected.timed_out);
            REQUIRE_FALSE(actual.timed_out);
            REQUIRE(expected.error.empty());
            REQUIRE(actual.error.empty());
            REQUIRE(expected.signal == 0);
            REQUIRE(actual.signal == 0);
            CHECK(actual.exit_code == expected.exit_code);
            CHECK(actual.out == expected.out);
            CHECK(actual.err.empty());
        }
    }
}
#endif
