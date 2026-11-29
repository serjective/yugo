#include "collection_support.h"
#include "hosted_compile.h"
#include "object_audit.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>
#include <map>

using namespace yugo;
namespace {
ModuleLoadResult global_library(std::string_view name) {
    if (name != "core") {
        return {{}, "unknown test module"};
    }
    return collection_test::library(name);
}
std::unique_ptr<Compilation> globals(std::string source, bool checking = true,
                                     Profile profile = Profile::Debug) {
    CompileOptions options;
    options.load_module = global_library;
    options.borrow_check = checking;
    options.profile = profile;
    return compile_for_host({{"globals.yugo", std::move(source)}}, options);
}
bool has_code(const Compilation& c, std::string_view code) {
    return std::any_of(c.diagnostics.all().begin(), c.diagnostics.all().end(),
                       [&](const Diagnostic& d) { return d.code == code; });
}
#ifdef YUGO_HAS_LLVM
ProcessResult native_globals(Compilation& c, unsigned optimization, std::string host = {}) {
    TempDirectory temporary;
    auto object = temporary.path() / "globals.o", binary = temporary.path() / "program";
    auto emitted = emit_llvm(c.module, c.sources, c.diagnostics,
                             {OutputKind::Object, optimization, host.empty()});
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(emitted.success);
    std::string error;
    REQUIRE(write_file(object, emitted.bytes, error));
    std::vector<std::string> command{"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o",
                                     binary.string()};
    if (!host.empty()) {
        auto source = temporary.path() / "host.c";
        REQUIRE(write_file(source, host, error));
        command.push_back(source.string());
    }
    auto link = run_process(command);
    INFO(link.err);
    INFO(link.error);
    REQUIRE(link.ok());
    return run_process({binary.string()});
}
#endif
void check_globals(const std::string& source, std::string_view output = {}) {
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            auto c = globals(source, checking, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            for (unsigned repeat = 0; repeat < 2; ++repeat) {
                auto result = mir::interpret(c->module);
                INFO(result.error);
                REQUIRE(result.ok());
                CHECK(result.result == 67);
                CHECK(result.output == output);
            }
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                auto result = native_globals(*c, optimization);
                INFO(result.err);
                CHECK(result.exit_code == 67);
                CHECK(result.out == output);
            }
#endif
        }
    }
}
}

TEST_CASE("globals initialize expressions and provide projected typed storage", "[globals]") {
    check_globals(R"(
struct Pair {
    var x: Int
    let y: Int
    func sum() -> Int { return self.x + self.y }
    mutating func increment() { self.x += 1 }
}
let answer: Int = identity<Int>(67)
let operation: (Int) -> Int = increment
let marker: Char = 'Č'
let data: [Int; 2] = [60, 7]
var pair: Pair = Pair(x: 59, y: 7)
var count: Int = 0
func identity<T>(_ value: T) -> T { return consume value }
func increment(_ value: Int) -> Int { return value + 1 }
func read(_ value: borrowing Int) -> Int { return value }
func main() -> Int {
    let answer = operation(66)
    assert(answer == 67 && marker == 'Č')
    let view = borrow data[1]
    assert(view.pointee == 7)
    unsafe {
        pair.increment()
        count += 1
        assert(count == 1 && pair.sum() == answer)
        let pointer: *mut Int = &count
        pointer.pointee = 2
        assert(count == 2)
    }
    return read(data[0]) + view.pointee
}
)");
}

TEST_CASE("global ownership retains copies and only destroys replaced or temporary values",
          "[globals][ownership]") {
    check_globals(R"(
import core
struct Resource { let id: Int; deinit { print(self.id) } }
func make() -> Resource {
    let temporary = Resource(id: 7)
    return Resource(id: 67)
}
let permanent: Resource = make()
var current: Resource = Resource(id: 60)
var shared: Shared<Resource> = core.shared<Resource>(Resource(id: 8))
func read(_ resource: borrowing Resource) -> Int { return resource.id }
func main() -> Int {
    unsafe {
        current = Resource(id: 9)
        let copy = shared
        let weak = core.downgrade<Resource>(copy)
        shared = core.shared<Resource>(Resource(id: 10))
        assert(copy.pointee.id == 8)
        drop(copy)
        switch core.upgrade<Resource>(weak) {
        case .none: {}
        case .some(let unexpected): assert(false)
        }
    }
    return read(permanent)
}
)",
                  "7\n60\n8\n");
}

TEST_CASE("global declaration access and ownership diagnostics are mandatory",
          "[globals][diagnostics]") {
    const std::vector<std::pair<std::string, std::string>> cases{
        {"let x = 67", "E0290"},
        {"let x: Int", "E0290"},
        {"let x: Void = print(67)", "E0290"},
        {"let x: Int = 67\nlet x: Int = 0", "E0202"},
        {"let x: Int = 67\nfunc x() {}", "E0202"},
        {"struct X {}\nlet X: Int = 67", "E0202"},
        {"unsafe let x: Int = 67", "E0290"},
        {"@extern(\"C\") let x: Int = 67", "E0805"},
        {"let x: Int = 67\nfunc f() { x = 0 }", "E0206"},
        {"var x: Int = 67\nfunc f() { print(x) }", "E0210"},
        {"var x: Int = 67\nfunc f() { x = 0 }", "E0210"},
        {"var x: Int = 67\nfunc f() { let r = borrow x }", "E0210"},
        {"let p: *Int = nil\nfunc f() { let q = p }", "E0210"},
        {"let x: Int = 67\nfunc f() { drop(x) }", "E0220"},
        {"var x: Int = 67\nfunc f() { unsafe { let y = consume x } }", "E0220"},
        {"let x: Int = 67\nlet r: Ref<Int> = borrow x", "E0217"},
        {"let x: Int = 67\nlet r: [Ref<Int>; 1] = [borrow x]", "E0217"},
        {"let x: Int = make()?\nfunc make() -> Optional<Int> { return .some(67) }", "E0222"},
        {"var x: Int = 67\nfunc unused<T>() { print(x) }", "E0210"},
        {"struct R { deinit {} }\nlet x: R = R()\nfunc f() { let y = x }", "E0220"},
    };
    for (bool checking : {true, false}) {
        for (const auto& [source, code] : cases) {
            CAPTURE(source, code, checking);
            auto c = globals(source, checking);
            INFO(c->diagnostics.render_text(c->sources));
            CHECK_FALSE(c->ok());
            CHECK(has_code(*c, code));
            CHECK_FALSE(has_code(*c, "E0901"));
        }
    }
    auto c = globals("var value: Int = 67\nfunc f() { print(value) }");
    const auto& d = c->diagnostics.all().front();
    CHECK(c->sources.text(d.span) == "value");
    REQUIRE_FALSE(d.labels.empty());
    CHECK(c->sources.text(d.labels.front().span) == "var value: Int = 67");
    CHECK(d.fixes.empty());
}

TEST_CASE("global initialization order follows dependencies filenames and declarations",
          "[globals][modules]") {
    using Files = std::vector<SourceInput>;
    const std::map<std::string, Files> modules{
        {"Trace", {{"Trace.yugo", "public func mark(_ n: Int) -> Int { print(n); return n }"}}},
        {"A",
         {{"A/z.yugo", "import Trace\npublic let z: Int = Trace.mark(3)"},
          {"A/a.yugo", "import Trace\npublic let a: Int = Trace.mark(1)\nprivate let hidden: Int = "
                       "Trace.mark(2)"}}},
        {"B", {{"B.yugo", "import Trace\npublic let b: Int = Trace.mark(4)"}}},
    };
    for (bool reverse : {false, true}) {
        CompileOptions options;
        options.load_module = [&](std::string_view name) {
            auto files = modules.at(std::string(name));
            if (reverse) {
                std::reverse(files.begin(), files.end());
            }
            return ModuleLoadResult{files, {}};
        };
        Files files{
            {"z.yugo",
             "import B\nimport A as G\nimport Trace\nlet last: Int = Trace.mark(6)\nfunc main() -> "
             "Int { assert(G.a == 1 && G.z == 3 && B.b == 4 && first == 5); return 67 }"},
            {"a.yugo", "import Trace\nlet first: Int = Trace.mark(5)"}};
        if (reverse) {
            std::reverse(files.begin(), files.end());
        }
        auto c = compile_for_host(files, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        INFO(result.error);
        CHECK(result.result == 67);
        CHECK(result.output == "1\n2\n3\n4\n5\n6\n");
#ifdef YUGO_HAS_LLVM
        auto run = native_globals(*c, reverse ? 2 : 0);
        CHECK(run.exit_code == 67);
        CHECK(run.out == result.output);
#endif
    }
}

TEST_CASE("global early access traps including calls cycles and address acquisition",
          "[globals][diagnostics]") {
    const std::string mark = "func mark(_ n: Int) -> Int { print(n); return n }\n";
    for (const auto& source :
         {mark + "let first: Int = later\nlet later: Int = mark(67)\nfunc main() {}",
          mark + "let first: Int = read()\nlet later: Int = mark(67)\nfunc read() -> Int { return "
                 "later }\nfunc main() {}",
          mark + "let first: Int = read()\nfunc read() -> Int { return first }\nfunc main() {}",
          mark + "let pointer: *Int = address()\nlet later: Int = mark(67)\nfunc address() -> *Int "
                 "{ unsafe { return &later } }\nfunc main() {}"}) {
        for (bool checking : {true, false}) {
            CAPTURE(source, checking);
            auto c = globals(source, checking);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            auto result = mir::interpret(c->module);
            CHECK_FALSE(result.ok());
            CHECK(result.error.find("before initialization completed") != std::string::npos);
            CHECK(result.trap_span.file);
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                auto run = native_globals(*c, optimization);
                CHECK(run.exit_code == 101);
                CHECK(run.err.find("globals.yugo:") != std::string::npos);
                CHECK(run.err.find("before initialization completed") != std::string::npos);
            }
#endif
        }
    }
}

TEST_CASE("global loans retain identity without entering local ownership state",
          "[globals][borrowing]") {
    for (auto source :
         {"var x: Int = 67\nfunc f() { unsafe { let r = borrow x; x = 0; print(r.pointee) } }",
          "var x: Int = 67\nfunc f() { unsafe { let r = inout x; print(x); print(r.pointee) } }",
          "let x: Int = 67\nfunc f(_ y: borrowing Int) -> Ref<Int> from y { return borrow x }"}) {
        auto checked = globals(source);
        INFO(checked->diagnostics.render_text(checked->sources));
        CHECK_FALSE(checked->ok());
        CHECK((has_code(*checked, "E0211") || has_code(*checked, "E0218")));
        auto trusted = globals(source, false);
        INFO(trusted->diagnostics.render_text(trusted->sources));
        CHECK(trusted->ok());
    }
    check_globals(R"(
struct Pair { var a: Int; var b: Int }
var value: Pair = Pair(a: 60, b: 7)
var other: Int = 0
func main() -> Int {
    unsafe {
        let r = borrow value.a
        value.b = 7
        other = 67
        let local = other
        return r.pointee + value.b + local - other
    }
}
)");
}

TEST_CASE("global imports enforce visibility and resolve values before callable or type lookup",
          "[globals][modules]") {
    CompileOptions options;
    options.load_module = [](std::string_view name) -> ModuleLoadResult {
        if (name != "Values") {
            return {{}, "unknown"};
        }
        return {{{"Values/a.yugo", R"(
public struct Pair { public let x: Int; public func read() -> Int { return self.x } }
public let pair: Pair = Pair(x: 60)
public let callback: (Int) -> Int = plusSeven
func plusSeven(_ x: Int) -> Int { return x + 7 }
let hidden: Int = 0
private let privateValue: Int = 1
public var mutableValue: Int = 0
)"}},
                {}};
    };
    auto c = compile_for_host({{"main.yugo", R"(
import Values as V
func main() -> Int {
    unsafe { V.mutableValue = 67 }
    return V.callback(V.pair.read())
}
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    CHECK(result.result == 67);
    for (const auto& body : {"print(V.hidden)", "print(V.privateValue)", "print(V.mutableValue)"}) {
        auto invalid = compile_for_host(
            {{"main.yugo", "import Values as V\nfunc f() { " + std::string(body) + " }"}}, options);
        INFO(invalid->diagnostics.render_text(invalid->sources));
        CHECK_FALSE(invalid->ok());
        CHECK((has_code(*invalid, "E0242") || has_code(*invalid, "E0210")));
    }
    auto conflict =
        compile_for_host({{"main.yugo", "import Values as V\nlet V: Int = 67"}}, options);
    CHECK(has_code(*conflict, "E0242"));
    auto private_file = compile_for_host({{"a.yugo", "private let hidden: Int = 67"},
                                          {"b.yugo", "func f() -> Int { return hidden }"}});
    CHECK(has_code(*private_file, "E0242"));
    auto missing_import = compile_for_host(
        {{"a.yugo", "import Values as V"}, {"b.yugo", "func f() -> Int { return V.pair.x }"}},
        options);
    CHECK_FALSE(missing_import->ok());
}

TEST_CASE("global initializers retain safety defaults short circuit and numeric profile semantics",
          "[globals]") {
    check_globals(R"(
unsafe module
var value: Int = 60
let answer: Int = value + 7
let skipped: Bool = false && later
let later: Bool = true
let N: Int = 0
safe func size<const N: Int>() -> Int { return N }
safe func main() -> Int {
    assert(!skipped && later && size<67>() == 67)
    unsafe { value += 7; return value }
}
)");
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            auto c = globals("let value: i8 = add(127)\nfunc add(_ n: i8) -> i8 { return n + 1 }\n"
                             "func main() { print(value) }",
                             checking, profile);
            REQUIRE(c->ok());
            auto result = mir::interpret(c->module);
            CHECK(result.ok() == (profile == Profile::Release));
            if (profile == Profile::Release) {
                CHECK(result.output == "-128\n");
            }
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                auto run = native_globals(*c, optimization);
                CHECK(run.exit_code == (profile == Profile::Release ? 0 : 101));
                CHECK(run.out == result.output);
            }
#endif
        }
    }
}

TEST_CASE("non Sync globals need unsafe but Mutex globals provide safe interior mutation",
          "[globals][guards]") {
    for (bool checking : {true, false}) {
        auto rejected = globals("import core\nlet cell: Kutu<Int> = core.kutu<Int>(67)\n"
                                "func f() { let r = core.read_kutu<Int>(cell) }",
                                checking);
        INFO(rejected->diagnostics.render_text(rejected->sources));
        CHECK(has_code(*rejected, "E0210"));
        auto scoped = globals("import core\nlet lock: Mutex<Int> = core.mutex<Int>(67)\n"
                              "let held: MutexGuard<Int> = core.lock_mutex<Int>(lock)",
                              checking);
        CHECK(has_code(*scoped, "E0217"));
    }
    check_globals(R"(
import core
let counter: Mutex<Int> = core.mutex<Int>(60)
let cell: Kutu<Int> = core.kutu<Int>(7)
let pointer: *Int = nil
func main() -> Int {
    let held = core.lock_mutex<Int>(counter)
    unsafe {
        let r = core.read_kutu<Int>(cell)
        held.pointee += r.pointee
        assert(pointer == nil)
    }
    return held.pointee
}
)");
}

TEST_CASE("global MIR rejects malformed storage roots ownership and publication",
          "[globals][mir]") {
    auto c = globals("func mark(_ n: Int) -> Int { print(n); return n }\n"
                     "let first: Int = mark(60)\nvar second: Int = mark(7)\n"
                     "func main() -> Int { unsafe { second += 0; return first + second } }");
    REQUIRE(c->ok());
    auto load = [](mir::Module& m) -> mir::Instruction& {
        for (auto& b : m.functions[m.main.value].blocks) {
            for (auto& in : b.instructions) {
                if (in.op == mir::Op::Load) {
                    return in;
                }
            }
        }
        throw std::logic_error("test needs a load");
    };
    auto publications = [](mir::Module& m) {
        std::vector<mir::Instruction*> result;
        for (auto initializer : m.initializers) {
            for (auto& b : m.functions[initializer.value].blocks) {
                for (auto& in : b.instructions) {
                    if (in.op == mir::Op::GlobalInit) {
                        result.push_back(&in);
                    }
                }
            }
        }
        return result;
    };
    const std::vector<std::function<void(mir::Module&)>> mutations{
        [](auto& m) { m.globals.clear(); },
        [](auto& m) { m.initializer = {}; },
        [](auto& m) { m.initializer = mir::FunctionId{UINT32_MAX}; },
        [](auto& m) { m.initializer = m.main; },
        [](auto& m) { m.functions[m.initializer.value].exported = true; },
        [](auto& m) { m.globals[1].type = mir::TypeId{UINT32_MAX}; },
        [](auto& m) { m.globals[1].type = mir::builtin(mir::Builtin::Void); },
        [](auto& m) {
            m.globals[1].type = m.types.pointer(mir::builtin(mir::Builtin::I64), false, true);
        },
        [](auto& m) { m.globals[2].name = m.globals[1].name; },
        [](auto& m) { m.globals[2].mutable_global = false; },
        [&](auto& m) { load(m).place.base = mir::GlobalId{UINT32_MAX}; },
        [&](auto& m) { load(m).place.base = mir::GlobalId{}; },
        [&](auto& m) { load(m).place.base.kind = static_cast<cfg::PlaceRoot::Kind>(67); },
        [&](auto& m) { load(m).op = mir::Op::Move; },
        [&](auto& m) {
            auto& in = load(m);
            in.op = mir::Op::Drop;
            in.result = {};
        },
        [&](auto& m) { publications(m)[0]->place.base = mir::GlobalId{2}; },
        [&](auto& m) { publications(m)[1]->place.base = mir::GlobalId{1}; },
        [&](auto& m) { publications(m)[0]->place.base = mir::LocalId{1}; },
        [&](auto& m) {
            auto& in = *publications(m)[1];
            in = {};
            in.op = mir::Op::Print;
            in.operands = {mir::LocalId{1}};
        },
        [&](auto& m) {
            auto& in = load(m);
            in = *publications(m)[0];
        },
        [&](auto& m) {
            auto& in = load(m);
            in = {};
            in.op = mir::Op::Call;
            in.callee = m.initializer;
        },
        [&](auto& m) {
            auto& in = load(m);
            auto callable = m.types.function({{}, mir::builtin(mir::Builtin::Void), false});
            m.functions[m.main.value].locals[in.result.value].type = callable;
            in.op = mir::Op::FunctionAddress;
            in.place = {};
            in.callee = m.initializer;
        },
    };
    for (size_t i = 0; i < mutations.size(); ++i) {
        CAPTURE(i);
        auto module = c->module;
        mutations[i](module);
        Diagnostics diagnostics;
        bool valid = true;
        REQUIRE_NOTHROW(valid = mir::verify(module, diagnostics));
        INFO(diagnostics.render_text(c->sources));
        CHECK_FALSE(valid);
        REQUIRE(diagnostics.has_errors());
        CHECK(diagnostics.all().front().code == "E0901");
        CHECK_FALSE(mir::interpret(module).ok());
    }
    auto huge = globals("let huge: [Int; 600000] = make()\n"
                        "func make() -> [Int; 600000] { return make() }\nfunc main() {}");
    REQUIRE(huge->ok());
    auto bounded = mir::interpret(huge->module);
    CHECK(bounded.error == "interpreter global storage budget exceeded");
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("workers use initialized globals and safe global Mutex storage",
          "[globals][threads][native]") {
    const std::string source = R"(
import core
let answer: Int = 67
let counter: Mutex<Int> = core.mutex<Int>(0)
func worker(_ count: Int) -> Int {
    for i in 0..<count { let held = core.lock_mutex<Int>(counter); held.pointee += 1 }
    return answer
}
let duringStartup: Int = startWorker()
func startWorker() -> Int {
    let t = core.spawn<Int, Int>(worker, 7)
    return core.join<Int>(consume t)
}
func main() -> Int {
    let a = core.spawn<Int, Int>(worker, 60)
    let b = core.spawn<Int, Int>(worker, 7)
    assert(core.join<Int>(consume a) == 67)
    assert(core.join<Int>(consume b) == 67)
    let held = core.lock_mutex<Int>(counter)
    assert(held.pointee == 74 && duringStartup == 67)
    return answer
}
)";
    for (bool checking : {true, false}) {
        auto c = globals(source, checking);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        for (unsigned optimization : {0u, 2u}) {
            auto run = native_globals(*c, optimization);
            INFO(run.err);
            CHECK(run.exit_code == 67);
        }
    }
    auto early = globals(R"(
import core
let first: Int = startWorker()
let later: Int = mark(67)
func mark(_ n: Int) -> Int { print(n); return n }
func worker(_ ignored: Int) -> Int { return later }
func startWorker() -> Int {
    let t = core.spawn<Int, Int>(worker, 0)
    return core.join<Int>(consume t)
}
func main() {}
)");
    INFO(early->diagnostics.render_text(early->sources));
    REQUIRE(early->ok());
    for (unsigned optimization : {0u, 2u}) {
        auto run = native_globals(*early, optimization);
        CHECK(run.exit_code == 101);
        CHECK(run.err.find("Main.later") != std::string::npos);
    }
}

TEST_CASE("global constructors run for C hosted objects without a Yugo entry",
          "[globals][native][ffi]") {
    auto c = globals(R"(
let value: Int = setup()
func setup() -> Int { print(7); return 67 }
@export("C") func answer() -> i32 { return i32(value) }
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        auto run = native_globals(*c, optimization, R"(
#include <stdint.h>
extern int32_t answer(void);
int main(void) { return answer() == answer() ? answer() : 1; }
)");
        CHECK(run.exit_code == 67);
        CHECK(run.out == "7\n");
    }
}

TEST_CASE("ELF objects register global constructors in .init_array", "[globals][native][ffi]") {
    CompileOptions options;
    options.load_module = global_library;
    options.target.triple = "arm64-linux";
    auto c = compile_for_host({{"globals.yugo", R"(
let izmit_base: Int = izmit_setup()
func izmit_setup() -> Int { print(6); return 60 }
@export("C") func izmit_value() -> Int { return izmit_base + 7 }
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                 {OutputKind::Object, optimization, false});
        REQUIRE(emitted.success);
        auto sections = object_audit::section_names(emitted.bytes);
        CHECK(std::find(sections.begin(), sections.end(), ".init_array") != sections.end());
        CHECK(std::find(sections.begin(), sections.end(), ".ctors") == sections.end());
    }
}
#endif
