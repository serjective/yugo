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
static std::unique_ptr<Compilation> collections(std::string source, bool checking = true) {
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
    return compile_for_host({{"collections.yugo", std::move(source)}}, options);
}
TEST_CASE("source Buffer and Array grow freeze and copy without hidden payload cloning",
          "[collections]") {
    const std::string source = R"(
import core
struct Resource { var id: Int; deinit { print(self.id) } }
func main() -> Int {
    var buffer = core.buffer<Resource>(capacity: 0)
    buffer.append(Resource(id: 60))
    buffer.append(Resource(id: 7))
    buffer.append(Resource(id: 5))
    buffer.append(Resource(id: 4))
    buffer.append(Resource(id: 3))
    assert(buffer.count() == 5)
    assert(buffer.capacity() >= buffer.count())
    switch buffer.pop() {
    case .none: return 1
    case .some(let popped): assert(popped.id == 3)
    }
    let view = buffer.mutable_span()
    let (first, rest) = core.split_write<Resource>(consume view, at: 1)
    let left = borrow first[0]
    rest[0].id = 7
    assert(left.pointee.id == 60)
    let array = core.freeze<Resource>(consume buffer)
    let alias = array
    drop(array)
    assert(alias.count() == 4)
    assert(alias.at(0).pointee.id == 60)
    drop(alias)
    let owner = core.shared<Resource>(Resource(id: 67))
    var owners = core.buffer<Shared<Resource>>(capacity: 1)
    owners.append(owner)
    owners.append(owner)
    let frozen = core.freeze<Shared<Resource>>(consume owners)
    var copy = core.copy_to_buffer<Shared<Resource>>(frozen)
    copy.append(owner)
    assert(copy.count() == 3)
    assert(frozen.count() == 2)
    drop(owner)
    drop(frozen)
    drop(copy)
    let allocator = core.system_allocator()
    switch core.try_buffer<Int>(capacity: -1, allocator: allocator) {
    case .some(let invalid): return 2
    case .none: return 67
    }
}
)";
    for (bool checking : {true, false}) {
        auto c = collections(source, checking);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.result == 67);
        CHECK(result.output == "3\n4\n5\n7\n60\n67\n");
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
TEST_CASE("collections reject stale borrows noncopyable copies and mutation through sharing",
          "[collections][diagnostics]") {
    for (auto body :
         {"let copy = buffer",
          "let view = buffer.span(); buffer.append(Resource(id: 7)); print(view.count)",
          "let view = buffer.mutable_span(); let frozen = core.freeze<Resource>(consume "
          "buffer); print(view.count)",
          "let frozen = core.freeze<Resource>(consume buffer); let clone = "
          "core.copy_to_buffer<Resource>(frozen)",
          "let frozen = core.freeze<Resource>(consume buffer); let element = "
          "frozen.at(0); element.pointee.id = 7"}) {
        auto c = collections(
            "import core\nstruct Resource { var id: Int; deinit {} }\nfunc main() { var buffer = "
            "core.buffer<Resource>(capacity: 1); buffer.append(Resource(id: 67)); " +
            std::string(body) + " }");
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code != "E0901");
    }
}
#ifdef YUGO_HAS_LLVM
TEST_CASE("failed Buffer growth and Array freeze return ownership unchanged",
          "[collections][native][ffi]") {
    TempDirectory directory;
    auto c_source = directory.path() / "allocator.c";
    auto object = directory.path() / "program.o";
    auto binary = directory.path() / "program";
    std::string error;
    REQUIRE(write_file(c_source, R"(
#include <stdint.h>
#include <stdlib.h>
typedef struct Context { uint64_t attempts, fail, live; } Context;
static uint64_t destroyed;
void* new_context(void) { return calloc(1, sizeof(Context)); }
void fail_next(void* context, uint64_t offset) { Context* c = context; c->fail = c->attempts + offset; }
void* allocate(void* context, uint64_t size, uint64_t alignment) {
    Context* c = context;
    if (++c->attempts == c->fail) return 0;
    void* p = 0;
    if (posix_memalign(&p, alignment < sizeof(void*) ? sizeof(void*) : alignment, size ? size : 1)) return 0;
    ++c->live; return p;
}
void deallocate(void* context, void* p, uint64_t size, uint64_t alignment) {
    (void)size; (void)alignment; Context* c = context; if (!c->live) abort(); --c->live; free(p);
}
void destroy(void* context) { Context* c = context; if (c->live) abort(); ++destroyed; free(c); }
uint64_t destruction_count(void) { return destroyed; }
)",
                       error));
    auto c = collections(R"(
import core
@extern("C") unsafe func new_context() -> UnsafeMutablePointer<Void>
@extern("C") unsafe func fail_next(_ context: UnsafeMutablePointer<Void>, _ offset: UInt)
@extern("C") unsafe func allocate(_ context: UnsafeMutablePointer<Void>, _ size: UInt, _ alignment: UInt) -> UnsafeMutablePointer<Void>
@extern("C") unsafe func deallocate(_ context: UnsafeMutablePointer<Void>, _ pointer: UnsafeMutablePointer<Void>, _ size: UInt, _ alignment: UInt)
@extern("C") unsafe func destroy(_ context: UnsafeMutablePointer<Void>)
@extern("C") unsafe func destruction_count() -> UInt
struct Resource { let id: Int; deinit { print(self.id) } }
func main() -> Int {
    unsafe {
        let context = new_context()
        switch core.make_allocator(context, allocate: allocate, deallocate: deallocate, destroy: destroy) {
        case .none: return 1
        case .some(let allocator):
            switch core.try_buffer<Resource>(capacity: 1, allocator: allocator) {
            case .none: return 2
            case .some(var buffer):
                buffer.append(Resource(id: 60))
                fail_next(context, 1)
                switch buffer.try_append(Resource(id: 67)) {
                case .ok(let unit): return 3
                case .err(let original): assert(original.id == 67)
                }
                fail_next(context, 1)
                switch buffer.try_append(Resource(id: 7)) {
                case .ok(let unit): return 4
                case .err(let original): assert(original.id == 7)
                }
                assert(buffer.count() == 1)
                assert(buffer.at(0).pointee.id == 60)
                fail_next(context, 1)
                switch core.try_freeze<Resource>(consume buffer) {
                case .ok(let array): return 5
                case .err(let original): assert(original.count() == 1)
                }
            }
            drop(allocator)
            assert(destruction_count() == 1)
        }
    }
    return 67
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                 {OutputKind::Object, optimization, true});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(emitted.success);
        REQUIRE(write_file(object, emitted.bytes, error));
        auto linked = run_process({"/usr/bin/cc", c_source.string(), object.string(),
                                   YUGO_TEST_RUNTIME, "-o", binary.string()});
        INFO(linked.err);
        REQUIRE(linked.ok());
        auto run = run_process({binary.string()});
        INFO(run.err);
        CHECK(run.exit_code == 67);
        CHECK(run.out == "67\n7\n60\n");
    }
}
#endif
