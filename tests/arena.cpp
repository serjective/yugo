#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
static std::vector<std::string> core_files() {
    std::vector<std::string> files;
    for (const auto& entry :
         std::filesystem::directory_iterator(std::filesystem::path(YUGO_TEST_STDLIB) / "core")) {
        if (entry.path().extension() == ".yugo") {
            files.push_back(entry.path().filename().string());
        }
    }
    std::sort(files.begin(), files.end());
    return files;
}
static std::unique_ptr<Compilation> arenas(std::string source, bool checking = true) {
    CompileOptions options;
    options.borrow_check = checking;
    options.load_module = [](std::string_view name) -> ModuleLoadResult {
        if (name != "core") {
            return {{}, "unexpected module"};
        }
        ModuleLoadResult result;
        for (const auto& file : core_files()) {
            auto path = std::filesystem::path(YUGO_TEST_STDLIB) / "core" / file;
            auto text = read_file(path, result.error);
            if (!text) {
                break;
            }
            result.files.push_back({path.string(), *text});
        }
        return result;
    };
    return compile_for_host({{"arena.yugo", std::move(source)}}, options);
}
TEST_CASE("source arenas keep payload and weak storage live across failed resets", "[arena]") {
    const std::string source = R"(
import core
struct Resource { let id: Int; deinit { print(self.id) } }
func main() -> Int {
    let arena = core.arena(capacity: 4096)
    let alias = arena
    let allocator = core.arena_allocator(arena)
    drop(arena)
    assert(core.reset_arena(alias))
    switch core.try_shared<Resource>(Resource(id: 67), allocator: allocator) {
    case .err(let original): return 1
    case .ok(let owner):
        let weak = core.downgrade<Resource>(owner)
        assert(!core.reset_arena(alias))
        drop(owner)
        assert(!core.reset_arena(alias))
        switch core.upgrade<Resource>(weak) {
        case .some(let unexpected): return 2
        case .none: print(60)
        }
        drop(weak)
        assert(core.reset_arena(alias))
    }
    switch core.try_buffer<Int>(capacity: 8, allocator: allocator) {
    case .none: return 3
    case .some(var buffer):
        buffer.append(67)
        let view = buffer.span()
        assert(!core.reset_arena(alias))
        assert(view[0] == 67)
        let frozen = core.freeze<Int>(consume buffer)
        assert(!core.reset_arena(alias))
        assert(frozen.at(0).pointee == 67)
    }
    assert(core.reset_arena(alias))
    let empty = core.arena(capacity: 0)
    let emptyAllocator = core.arena_allocator(empty)
    switch core.try_unique<Resource>(Resource(id: 7), allocator: emptyAllocator) {
    case .ok(let unexpected): return 4
    case .err(let original): assert(original.id == 7)
    }
    assert(core.reset_arena(empty))
    switch core.try_arena(capacity: -1) {
    case .some(let unexpected): return 5
    case .none: return 67
    }
}
)";
    for (bool checking : {true, false}) {
        auto c = arenas(source, checking);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.result == 67);
        CHECK(result.output == "67\n60\n7\n");
#ifdef YUGO_HAS_LLVM
        for (unsigned optimization : {0u, 2u}) {
            TempDirectory directory;
            auto object = directory.path() / "program.o";
            auto binary = directory.path() / "program";
            auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                     {OutputKind::Object, optimization, true});
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(emitted.success);
            std::string error;
            REQUIRE(write_file(object, emitted.bytes, error));
            auto linked = run_process(
                {"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
            INFO(linked.err);
            REQUIRE(linked.ok());
            auto run = run_process({binary.string()});
            INFO(run.err);
            CHECK(run.exit_code == 67);
            CHECK(run.out == result.output);
        }
#endif
    }
}
TEST_CASE("an ordinary allocator cannot be reset as an arena", "[arena][diagnostics]") {
    auto c = arenas("import core\nfunc main() { let allocator = core.system_allocator(); "
                    "core.reset_arena(allocator) }");
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0203");
}
TEST_CASE("interpreter arena allocation has a bounded live budget", "[arena]") {
    auto c = arenas(R"(
import core
func main() -> Int {
    switch core.try_arena(capacity: 67108865) {
    case .some(let unexpected): return 1
    case .none: return 67
    }
}
)");
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
}
