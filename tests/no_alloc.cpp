#include "collection_support.h"
#include "lsp_support.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/mir.h"
#include <catch2/catch_test_macros.hpp>
#include <regex>
#include <set>
#include <sstream>

using namespace yugo;

namespace {
std::unique_ptr<Compilation> built(std::string source, Profile profile = Profile::Debug) {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.max_errors = 100;
    options.target.triple = "arm64-none";
    options.profile = profile;
    return compile({{"kotor.yugo", std::move(source)}}, options);
}
std::vector<const Diagnostic*> coded(const Compilation& c, std::string_view code) {
    std::vector<const Diagnostic*> result;
    for (const auto& d : c.diagnostics.all()) {
        if (d.code == code) {
            result.push_back(&d);
        }
    }
    return result;
}
bool contains(std::string_view text, std::string_view part) {
    return text.find(part) != std::string_view::npos;
}
std::string handler(std::string_view body, std::string_view prelude = "") {
    return R"(import bare
import core
struct KotorHeap: bare.Heap {
    typealias Flags = ()
    safe static func allocate(size: UInt, alignment: UInt, flags: ()) -> *mut u8 { return nil }
    unsafe static func deallocate(_ pointer: *mut u8, size: UInt, alignment: UInt) {}
}
)" + std::string(prelude) +
           "\n@no_alloc\nunsafe func kotor_handler(_ x: Int) -> Int {\n" + std::string(body) +
           "\n}\n";
}
}

TEST_CASE("every allocation reached from @no_alloc is E0851", "[no-alloc][diagnostics]") {
    struct Case {
        std::string body, message;
    };
    const std::string prelude =
        R"(@extern("C", name: "kotor_foreign") unsafe func kotor_foreign() -> Int
@extern("C", name: "kotor_callback") unsafe func kotor_callback() -> (Int) -> Int
struct KotorGuard {
    var count: Int
    deinit { _ = KotorHeap.allocate(size: 8, alignment: 8, flags: ()) }
})";
    for (const auto& prizren : {
             Case{"    var log = bare.Vector<Int, KotorHeap>.empty()\n"
                  "    _ = log.try_push(x, flags: ())\n    return log.count()",
                  "'bare.Vector.try_push' may allocate (a bare.Heap allocation)"},
             Case{"    switch bare.Box<Int, KotorHeap>.try_new(x, flags: ()) {\n"
                  "        case .ok(let boxed): return boxed.get().pointee\n"
                  "        case .err(_): return 0\n    }",
                  "'bare.Box.try_new' may allocate (a bare.Heap allocation)"},
             Case{"    _ = KotorHeap.allocate(size: 8, alignment: 8, flags: ())\n    return x",
                  "this call may allocate (a bare.Heap allocation)"},
             Case{"    return kotor_foreign()",
                  "this call may allocate (a foreign function not declared @no_alloc)"},
             Case{"    let f = kotor_callback()\n    return f(x)",
                  "this call may allocate (a call whose target cannot be checked)"},
             Case{"    let kept = KotorGuard(count: x)\n    return kept.count",
                  "this call may allocate (a bare.Heap allocation)"},
         }) {
        CAPTURE(prizren.body);
        auto c = built(handler(prizren.body, prelude));
        INFO(c->diagnostics.render_text(c->sources));
        auto errors = coded(*c, "E0851");
        REQUIRE(!errors.empty());
        auto site = std::find_if(errors.begin(), errors.end(), [&](const Diagnostic* d) {
            return contains(d->message, prizren.message);
        });
        REQUIRE(site != errors.end());
        CHECK(contains((*site)->message, "in code reached from a @no_alloc function"));
        REQUIRE(!(*site)->labels.empty());
        CHECK(contains((*site)->labels.back().message,
                       "reached from @no_alloc function Main.kotor_handler"));
        CHECK(!(*site)->notes.empty());
    }
    auto chained = built(
        handler("    return kotor_step(x)",
                "func kotor_step(_ v: Int) -> Int { return kotor_more(v) }\n"
                "func kotor_more(_ v: Int) -> Int {\n"
                "    _ = KotorHeap.allocate(size: 67, alignment: 8, flags: ())\n    return v\n}"));
    auto errors = coded(*chained, "E0851");
    REQUIRE(errors.size() == 1);
    CHECK(chained->sources.text(errors[0]->span) ==
          "KotorHeap.allocate(size: 67, alignment: 8, flags: ())");
    REQUIRE(errors[0]->labels.size() == 3);
    CHECK(errors[0]->labels[0].message == "called from Main.kotor_step");
    CHECK(errors[0]->labels[1].message == "called from Main.kotor_handler");
    CHECK(errors[0]->notes.back() ==
          "allocate before entering, or keep a fixed capacity: bare.FixedVector, "
          "bare.RingBuffer, bare.FixedString, or Vector.push_within_capacity");
    CHECK(contains(chained->diagnostics.render_json(chained->sources), "\"E0851\""));
    auto callback =
        built(handler("    return kotor_lock.with({ [x] (count: inout Int) -> Int in\n"
                      "        _ = KotorHeap.allocate(size: 8, alignment: 8, flags: ())\n"
                      "        count += x\n        return count\n    })",
                      "static let kotor_lock: bare.SpinLock<Int> = bare.spin_lock(0)"));
    errors = coded(*callback, "E0851");
    REQUIRE(errors.size() == 1);
    CHECK(callback->sources.text(errors[0]->span) ==
          "KotorHeap.allocate(size: 8, alignment: 8, flags: ())");
    auto malloc_heap = built(handler(
        "    _ = KotorMallocHeap.allocate(size: 8, alignment: 8, flags: ())\n    return x",
        R"(@extern("C", name: "kotor_malloc") unsafe func kotor_malloc(_ size: UInt) -> *mut u8
struct KotorMallocHeap: bare.Heap {
    typealias Flags = ()
    safe static func allocate(size: UInt, alignment: UInt, flags: ()) -> *mut u8 {
        unsafe { return kotor_malloc(size) }
    }
    unsafe static func deallocate(_ pointer: *mut u8, size: UInt, alignment: UInt) {}
})"));
    errors = coded(*malloc_heap, "E0851");
    REQUIRE(errors.size() == 1);
    CHECK(contains(errors[0]->message, "(a bare.Heap allocation)"));
    std::string many;
    for (int k = 0; k < 40; ++k) {
        many += "    _ = KotorHeap.allocate(size: " + std::to_string(k + 1) +
                ", alignment: 8, flags: ())\n";
    }
    auto flood = built(handler(many + "    return x"));
    CHECK(coded(*flood, "E0851").size() == 32);
}

TEST_CASE("the environment's memory functions and every library call are followed", "[no-alloc]") {
    auto memset = built(handler(
        "    return x",
        R"(@extern("C", name: "kotor_fill") unsafe func kotor_fill(_ to: *mut u8, _ count: UInt)
@export("C", name: "memset")
unsafe func kotor_memset(_ to: *mut u8, _ byte: i32, _ count: UInt) -> *mut u8 {
    kotor_fill(to, count)
    return to
})"));
    INFO(memset->diagnostics.render_text(memset->sources));
    auto errors = coded(*memset, "E0851");
    REQUIRE(errors.size() == 1);
    CHECK(contains(errors[0]->message, "(a foreign function not declared @no_alloc)"));
    CHECK(contains(errors[0]->labels[0].message, "called implicitly from Main.kotor_handler"));
    auto twice = built(handler("    var log = bare.Vector<Int, KotorHeap>.empty()\n"
                               "    _ = log.try_push(x, flags: ())\n"
                               "    _ = log.try_push(x, flags: ())\n    return log.count()"));
    INFO(twice->diagnostics.render_text(twice->sources));
    CHECK(coded(*twice, "E0851").size() == 2);
}

TEST_CASE("process builds count the runtime's allocations", "[no-alloc]") {
    CompileOptions options;
    options.load_module = collection_test::library;
    auto c = compile_for_host({{"kotor.yugo", R"(import core
@no_alloc
func kotor_hosted(_ x: Int) -> Int {
    let owned = core.shared<Int>(x)
    var numbers = core.buffer<Int>(capacity: 4)
    numbers.append(x)
    return *owned &+ numbers.count()
}
func main() {
    print(kotor_hosted(67))
}
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    auto errors = coded(*c, "E0851");
    REQUIRE(errors.size() == 3);
    CHECK(errors[0]->message == "'core.shared' may allocate (the runtime's allocator) in code "
                                "reached from a @no_alloc function");
    CHECK(c->sources.text(errors[1]->span) == "core.buffer<Int>(capacity: 4)");
    CHECK(c->sources.text(errors[2]->span) == "numbers.append(x)");
}

TEST_CASE("calls through function values, any values and consumed closures are followed",
          "[no-alloc]") {
    auto table = built(handler("    return kotor_ops.value(x)", R"(struct KotorOps {
    let value: (Int) -> Int
}
func kotor_same(_ v: Int) -> Int { return v }
func kotor_heap(_ v: Int) -> Int {
    _ = KotorHeap.allocate(size: 8, alignment: 8, flags: ())
    return v
}
static let kotor_ops: KotorOps = KotorOps(value: kotor_same)
static let kotor_more: KotorOps = KotorOps(value: kotor_heap))"));
    INFO(table->diagnostics.render_text(table->sources));
    auto errors = coded(*table, "E0851");
    REQUIRE(errors.size() == 1);
    REQUIRE(!errors[0]->labels.empty());
    CHECK(errors[0]->labels[0].message ==
          "called from Main.kotor_handler through a function value");
    CompileOptions options;
    options.load_module = collection_test::library;
    auto once = compile_for_host({{"kotor.yugo", R"(import core
@no_alloc
func kotor_once(_ once: Unique<any CallOnce<() -> Int>>) -> Int {
    return (consume once)()
}
func main() -> Int {
    let concrete = core.unique({ [n = 67] consuming () -> Int in
        let owned = core.shared<Int>(n)
        return *owned
    })
    return kotor_once(Unique<any CallOnce<() -> Int>>(consume concrete))
}
)"}},
                                 options);
    INFO(once->diagnostics.render_text(once->sources));
    errors = coded(*once, "E0851");
    CHECK(std::any_of(errors.begin(), errors.end(), [](const Diagnostic* d) {
        return contains(d->message, "'core.shared' may allocate");
    }));
    auto formatted = built(handler("    var line = bare.FixedString<32>.empty()\n"
                                   "    _ = line.write(x)\n    return line.count()"));
    INFO(formatted->diagnostics.render_text(formatted->sources));
    CHECK(coded(*formatted, "E0851").empty());
}

TEST_CASE("code that never allocates compiles under @no_alloc", "[no-alloc]") {
    const std::string source = R"(import bare
import core
@no_alloc @extern("C", name: "kotor_free") unsafe func kotor_free(_ pointer: *mut u8)
struct KotorHeap: bare.Heap {
    typealias Flags = ()
    safe static func allocate(size: UInt, alignment: UInt, flags: ()) -> *mut u8 { return nil }
    unsafe static func deallocate(_ pointer: *mut u8, size: UInt, alignment: UInt) {
        kotor_free(pointer)
    }
}
immovable struct KotorTimer: bare.Linked {
    var link: bare.Link
    var deadline: Int
}
static let kotor_lock: bare.SpinLock<Int> = bare.spin_lock(0)
@no_alloc
unsafe func kotor_handler(_ x: Int, _ numbers: inout bare.Vector<Int, KotorHeap>,
                          _ boxed: bare.Box<Int, KotorHeap>, _ timer: *mut KotorTimer) -> Int {
    var fixed = bare.FixedVector<Int, 4>.empty()
    _ = fixed.push(x)
    var ring = bare.RingBuffer<Int, 4>.empty()
    _ = ring.push_back(x)
    var text = bare.FixedString<16>.empty()
    _ = text.append("ohrid")
    var total = fixed.count() &+ ring.count() &+ text.count()
    _ = numbers.push_within_capacity(x)
    total &+= numbers.pop() ?? 0
    total &+= boxed.get().pointee
    var pending = bare.List<KotorTimer>.empty()
    pending.push_back(timer)
    _ = pending.pop_front()
    total &+= kotor_lock.with({ [total] (count: inout Int) -> Int in
        count &+= total
        return count
    })
    return total
}
)";
    for (auto profile : {Profile::Debug, Profile::Release}) {
        CAPTURE(int(profile));
        auto c = built(source, profile);
        INFO(c->diagnostics.render_text(c->sources));
        CHECK(coded(*c, "E0851").empty());
        CHECK(c->ok());
    }
}

TEST_CASE("@no_alloc is a function attribute and @allocates the library's",
          "[no-alloc][diagnostics]") {
    for (const auto& [source, message] :
         {std::pair{"@no_alloc struct Kotor {}", "@no_alloc applies to functions"},
          {"@no_alloc(1) func kotor() {}", "@no_alloc takes no arguments"},
          {"@no_alloc @no_alloc func kotor() {}", "@no_alloc is given more than once"},
          {"@allocates func kotor() {}", "@allocates is reserved for the standard library"}}) {
        CAPTURE(source);
        auto c = built(source);
        auto errors = coded(*c, "E0844");
        REQUIRE(!errors.empty());
        CHECK(errors[0]->message == message);
    }
    auto requirement = built("protocol Kotor {\n    @no_alloc\n    static func ohrid() -> Int\n}");
    CHECK(!coded(*requirement, "E0251").empty());
}

TEST_CASE("the language server publishes E0851", "[no-alloc]") {
    lsp_test::Client ohrid(lsp_test::options());
    ohrid.initialize();
    const std::string document = "untitled:kotor";
    ohrid.open(document, "import core\n@no_alloc\nfunc kotor_owner() -> Int {\n"
                         "    let owned = core.shared<Int>(67)\n    return *owned\n}\n");
    ohrid.settle();
    auto published = ohrid.diagnostics(document);
    REQUIRE(published);
    auto codes = lsp_test::error_codes(*published);
    CHECK(std::find(codes.begin(), codes.end(), "E0851") != codes.end());
}

#ifdef YUGO_HAS_LLVM
namespace {
std::set<std::string> allocating_functions(const std::string& ir,
                                           const std::set<std::string>& heaps) {
    std::set<std::string> result;
    std::string current;
    std::regex define(R"(^define [^@]*@([\w.$]+)\()");
    std::regex call(R"(call [^@]*@([\w.$]+)\()");
    std::regex runtime(R"(^malloc$|^_yugo_rt_(\w+_)?allocate$|^_yugo_rt_(allocator_create|)"
                       R"(arena_create|)"
                       R"(thread_spawn|shared_take_unique)$|^_yugo_gpu_(allocate|queue)$)");
    std::istringstream lines(ir);
    std::string text;
    while (std::getline(lines, text)) {
        std::smatch match;
        if (std::regex_search(text, match, define)) {
            current = match[1];
            continue;
        }
        if (text == "}") {
            current.clear();
            continue;
        }
        if (current.empty() || !std::regex_search(text, match, call)) {
            continue;
        }
        std::string callee = match[1];
        if (heaps.contains(callee) || std::regex_match(callee, runtime)) {
            result.insert(current);
        }
    }
    return result;
}
size_t check_soundness(Compilation& c, std::string_view name) {
    auto allocates = mir::may_allocate(c.module);
    std::set<std::string> heaps;
    for (const auto& function : c.module.functions) {
        if (function.allocates) {
            heaps.insert(function.symbol);
        }
    }
    auto ir = emit_llvm(c.module, c.sources, c.diagnostics, {OutputKind::LLVM, 2, true});
    REQUIRE(ir.success);
    auto allocating = allocating_functions(ir.bytes, heaps);
    size_t agreed = 0;
    for (uint32_t f = 1; f < c.module.functions.size(); ++f) {
        const auto& function = c.module.functions[f];
        if (function.external || function.allocates || !allocating.contains(function.symbol)) {
            continue;
        }
        if (allocates[f]) {
            ++agreed;
            continue;
        }
        CAPTURE(name, function.name, function.symbol);
        FAIL_CHECK("a function the predicate calls allocation-free allocates");
    }
    return agreed;
}
}

TEST_CASE("the allocation predicate agrees with the code the backend emits", "[no-alloc][native]") {
    auto examples = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples";
    size_t checked = 0, agreed = 0;
    for (const auto& entry : std::filesystem::directory_iterator(examples)) {
        if (entry.path().extension() != ".yugo") {
            continue;
        }
        std::string error;
        auto text = read_file(entry.path(), error);
        REQUIRE(text);
        CompileOptions options;
        options.load_module = collection_test::library;
        auto c = compile_for_host({{entry.path().string(), *text}}, options);
        if (!c->ok()) {
            continue;
        }
        agreed += check_soundness(*c, entry.path().filename().string());
        ++checked;
    }
    CHECK(checked > 30);
    CHECK(agreed > 40);
    auto fixtures =
        std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "tests/fixtures/baremetal";
    std::vector<SourceInput> inputs;
    for (auto file : {"kotor.yugo", "start.yugo"}) {
        std::string error;
        auto text = read_file(fixtures / file, error);
        REQUIRE(text);
        inputs.push_back({(fixtures / file).string(), *text});
    }
    CompileOptions options;
    options.load_module = collection_test::library;
    options.target.triple = "arm64-none";
    auto image = compile(std::move(inputs), options);
    INFO(image->diagnostics.render_text(image->sources));
    REQUIRE(image->ok());
    CHECK(check_soundness(*image, "kotor.yugo") > 0);
}
#endif
