#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>
#include <regex>

using namespace yugo;

TEST_CASE("raw pointer shorthand and grouping preserve semantic and MIR identity",
          "[pointers][frontend]") {
    struct Case {
        std::string short_name, long_name, display;
    };
    for (const auto& test : std::vector<Case>{
             {"*Int", "UnsafePointer<Int>", "*i64"},
             {"*mut Int", "UnsafeMutablePointer<Int>", "*mut i64"},
             {"**Int", "UnsafePointer<UnsafePointer<Int>>", "**i64"},
             {"**mut Int", "UnsafePointer<UnsafeMutablePointer<Int>>", "**mut i64"},
             {"*mut *Int", "UnsafeMutablePointer<UnsafePointer<Int>>", "*mut *i64"},
             {"*mut *mut Int", "UnsafeMutablePointer<UnsafeMutablePointer<Int>>", "*mut *mut i64"},
             {"*Void", "UnsafePointer<Void>", "*Void"},
             {"*mut Void", "UnsafeMutablePointer<Void>", "*mut Void"},
             {"*Int?", "UnsafePointer<Optional<Int>>", "*Optional<i64>"},
             {"*(Int?)", "UnsafePointer<Optional<Int>>", "*Optional<i64>"},
             {"(*Int)?", "Optional<UnsafePointer<Int>>", "Optional<*i64>"},
             {"(*Int?)?", "Optional<UnsafePointer<Optional<Int>>>", "Optional<*Optional<i64>>"},
             {"*(Int)", "UnsafePointer<Int>", "*i64"},
             {"*(Int,)", "UnsafePointer<Tuple<Int>>", "*(i64,)"},
             {"*(Int, Bool,)", "UnsafePointer<Tuple<Int, Bool>>", "*(i64, Bool)"},
             {"*[Int; 2]", "UnsafePointer<[Int; 2]>", "*[i64; 2]"},
             {"[*mut Int; 2]", "[UnsafeMutablePointer<Int>; 2]", "[*mut i64; 2]"},
             {"*((Int) -> Int)", "UnsafePointer<(Int) -> Int>", "*((i64) -> i64)"},
             {"*mut (unsafe (Int) -> Int)", "UnsafeMutablePointer<unsafe (Int) -> Int>",
              "*mut (unsafe (i64) -> i64)"},
             {"(Int) -> *mut Int", "(Int) -> UnsafeMutablePointer<Int>", "(i64) -> *mut i64"},
             {"((Int,)) -> Int", "(Tuple<Int>) -> Int", "((i64,)) -> i64"},
             {"(Int,) -> Int", "(Int) -> Int", "(i64) -> i64"},
             {"((Int) -> Int)?", "Optional<(Int) -> Int>", "Optional<(i64) -> i64>"},
             {"((Int))", "Int", "i64"},
             {"(Int,)", "Tuple<Int>", "(i64,)"},
             {"*(mut)", "UnsafePointer<mut>", "*Main.mut"},
             {"*mutT", "UnsafePointer<mutT>", "*Main.mutT"},
         }) {
        INFO(test.short_name);
        auto c = compile_for_host(
            {{"pointer.yugo", "struct mut {}\nstruct mutT {}\nfunc same(_ a: " + test.short_name +
                                  ", _ b: " + test.long_name + ") {}"}});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        REQUIRE(c->semantics.functions.size() == 2);
        const auto& signature = c->semantics.functions[1];
        CHECK(signature.parameters[0].type == signature.parameters[1].type);
        CHECK(c->semantics.types[signature.parameters[0].type].name == test.display);
        REQUIRE(c->module.functions.size() == 2);
        const auto& concrete = c->module.functions[1];
        CHECK(concrete.parameters[0].type == concrete.parameters[1].type);
        CHECK(c->module.types[concrete.parameters[0].type].name == test.display);
        CHECK(mir::dump(c->module).find(test.display) != std::string::npos);
    }
}

TEST_CASE("pointer shorthand resolves imported and recursive generic pointees",
          "[pointers][generics][modules]") {
    CompileOptions options;
    options.load_module = [](std::string_view) -> ModuleLoadResult {
        return {{{"Nodes.yugo", "public struct Node<T> { public let value: T; "
                                "public let next: *Node<T> }"}},
                {}};
    };
    auto c = compile_for_host({{"main.yugo", R"(
import Nodes
struct Box<T> { let value: T }
func identity<T>(_ value: T) -> T { return consume value }
func main() -> Int {
    let node = Nodes.Node<Int>(value: 67, next: nil)
    unsafe {
        let pointer: *Nodes.Node<Int> = &node
        let box = Box<Box<*Nodes.Node<Int>>>(value: Box<*Nodes.Node<Int>>(value: pointer))
        let operation = identity<*Nodes.Node<Int>>
        return operation(box.value.value).pointee.value
    }
}
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
}

TEST_CASE("grouped pointer annotations retain complete occurrence ranges", "[pointers][frontend]") {
    const std::string spelling = "(*mut Optional<*Int?>)?";
    auto c = compile_for_host({{"range.yugo", "func f(_ value: " + spelling + ") {}"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto function = c->semantics.functions[1].syntax;
    auto parameter = c->ast.children(function).front();
    auto annotation = c->ast[parameter].annotation();
    CHECK(c->sources.text(c->ast[annotation].span) == spelling);
    CHECK((c->ast[annotation].marks & (Grouped | Optional)) == (Grouped | Optional));
    auto pointer = c->ast[annotation].grouped_type();
    CHECK(c->sources.text(c->ast[pointer].span) == "*mut Optional<*Int?>");
    auto optional = c->ast.children(pointer).front();
    CHECK(c->sources.text(c->ast[optional].span) == "Optional<*Int?>");
}

TEST_CASE("pointer syntax errors preserve diagnostics and bounded recovery",
          "[pointers][diagnostics][robustness]") {
    struct Case {
        std::string source, code, primary;
    };
    for (const auto& test : std::vector<Case>{
             {"func f(_ p: *) {}", "E0101", ")"},
             {"func f(_ p: *mut) {}", "E0101", ")"},
             {"func f(_ p: *(Int) -> Int) {}", "E0101", "->"},
             {"func f(_ p: *unsafe (Int) -> Int) {}", "E0101", "->"},
             {"func f(_ p: (*Int) {}", "E0101", "{"},
             {"func f(_ p: mut Int) {}", "E0101", "Int"},
             {"func f(_ p: unsafe *Int) {}", "E0260", "unsafe *Int"},
             {"func f(_ p: *(Void?)) {}", "E0203", "Void?"},
             {"func f(_ p: *Void) { unsafe { print(p.pointee) } }", "E0203", "p.pointee"},
             {"func f(_ p: *Int) { print(p.pointee) }", "E0210", "p.pointee"},
             {"unsafe func f(_ p: *Int) { p.pointee = 67 }", "E0206", "p.pointee"},
             {"func f(_ p: *Int) { print(*p) }", "E0210", "*p"},
         }) {
        INFO(test.source);
        auto c = compile_for_host({{"error.yugo", test.source}});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        const auto& error = c->diagnostics.all().front();
        CHECK(error.code == test.code);
        CHECK(c->sources.text(error.span) == test.primary);
        auto json = c->diagnostics.render_json(c->sources);
        CHECK(json.find("\"code\":" + json_quote(test.code)) != std::string::npos);
        CHECK(json.find("\"begin\":" + std::to_string(error.span.begin) +
                        ",\"end\":" + std::to_string(error.span.end)) != std::string::npos);
        for (const auto& diagnostic : c->diagnostics.all()) {
            CHECK(diagnostic.code != "E0901");
        }
        if (test.primary == "->") {
            CHECK(error.message.find("requires grouping") != std::string::npos);
            CHECK(error.fixes.empty());
        }
    }
    for (bool grouping : {false, true}) {
        std::string annotation(300, grouping ? '(' : '*');
        annotation += "Int";
        if (grouping) {
            annotation += std::string(300, ')');
        }
        auto c = compile_for_host({{"deep.yugo", "func f(_ p: " + annotation + ") {}"}});
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all().front().code == "E0101");
        CHECK(c->diagnostics.all().front().message.find("nesting exceeds") != std::string::npos);
    }
    for (auto spelling : {"*Int", "UnsafePointer<Int>"}) {
        auto c = compile_for_host({{"display.yugo", "func f(_ p: " + std::string(spelling) +
                                                        ") { let value: *mut Int = p }"}});
        REQUIRE_FALSE(c->ok());
        auto json = c->diagnostics.render_json(c->sources);
        CHECK(json.find("*i64") != std::string::npos);
        CHECK(json.find("*mut i64") != std::string::npos);
        CHECK(c->diagnostics.all().front().message.find("UnsafePointer") == std::string::npos);
    }
}

TEST_CASE("shorthand pointers and singleton tuples preserve execution and cleanup",
          "[pointers][manual][ownership]") {
    const std::string source = R"(
unsafe module
import raw
struct Resource { let value: Int; deinit { print(self.value) } }
safe func increment(_ value: Int) -> Int { return value + 7 }
func identity<T>(_ value: T) -> T { return consume value }
func main() -> Int {
    var value = 60
    let allocator = raw.system_allocator()
    switch raw.allocate<*mut Int>(count: 1, allocator: allocator) {
    case .none: return 1
    case .some(let storage):
        defer { raw.deallocate<*mut Int>(storage, count: 1, allocator: allocator) }
        raw.initialize<*mut Int>(storage, to: &value)
        defer { raw.destroy<*mut Int>(storage) }
        let pointers: *mut *mut Int = identity<*mut *mut Int>(storage)
        pointers.pointee.pointee = 67
        let readonly: *Int = raw.as_const<Int>(pointers.pointee)
        assert(readonly.pointee == 67)
        let optional: (*Int)? = .some(readonly)
        switch optional { case .some(let p): assert(p.pointee == value); case .none: return 2 }
        let number: Int? = .some(value)
        let p: *Int? = &number
        switch p.pointee { case .some(let n): assert(n == value); case .none: return 3 }
    }
    let callback: (Int) -> Int = increment
    let pointer: *((Int) -> Int) = &callback
    assert(pointer.pointee(60) == value)
    let resource: (Resource,) = (Resource(value: value),)
    let moved: Tuple<Resource> = consume resource
    assert(moved.0.value == 67)
    let mut: (Int) = (6)
    let tuple: (Int, Bool,) = (mut * 10, true,)
    assert(tuple.0 + 7 == value)
    return 0
}
)";
    for (auto profile : {Profile::Debug, Profile::Release}) {
        for (bool checking : {true, false}) {
            CompileOptions options;
            options.profile = profile;
            options.borrow_check = checking;
            options.load_module = [](std::string_view name) -> ModuleLoadResult {
                REQUIRE(name == "raw");
                ModuleLoadResult result;
                for (auto file :
                     {"memory.yugo", "span.yugo", "vector.yugo", "arena.yugo", "interop.yugo"}) {
                    auto path = std::filesystem::path(YUGO_TEST_STDLIB) / "raw" / file;
                    auto text = read_file(path, result.error);
                    REQUIRE(text);
                    result.files.push_back({path.string(), *text});
                }
                return result;
            };
            auto c = compile_for_host({{"execution.yugo", source}}, options);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            auto result = mir::interpret(c->module);
            INFO(result.error);
            REQUIRE(result.ok());
            CHECK(result.result == 0);
            CHECK(result.output == "67\n");
#ifdef YUGO_HAS_LLVM
            TempDirectory directory;
            auto object = directory.path() / "pointer.o", binary = directory.path() / "pointer";
            unsigned optimization = profile == Profile::Debug ? 0 : 2;
            auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                     {OutputKind::Object, optimization, true});
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(emitted.success);
            std::string error;
            REQUIRE(write_file(object, emitted.bytes, error));
            auto link = run_process(
                {"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
            INFO(link.err);
            REQUIRE(link.ok());
            auto native = run_process({binary.string()});
            INFO(native.err);
            CHECK(native.ok());
            CHECK(native.out == result.output);
#endif
        }
    }
}

namespace {
std::unique_ptr<Compilation> pointer_program(const std::string& source, Profile profile,
                                             bool checking) {
    CompileOptions options;
    options.profile = profile;
    options.borrow_check = checking;
    options.load_module = [](std::string_view name) -> ModuleLoadResult {
        REQUIRE(name == "raw");
        ModuleLoadResult result;
        for (auto file :
             {"memory.yugo", "span.yugo", "vector.yugo", "arena.yugo", "interop.yugo"}) {
            auto path = std::filesystem::path(YUGO_TEST_STDLIB) / "raw" / file;
            auto source = read_file(path, result.error);
            REQUIRE(source);
            result.files.push_back({path.string(), *source});
        }
        return result;
    };
    return compile_for_host({{"pointer-expressions.yugo", source}}, options);
}
void check_pointer_program(const std::string& source, const std::string& output = "",
                           const std::string& trap = "") {
    for (auto profile : {Profile::Debug, Profile::Release}) {
        for (bool checking : {true, false}) {
            auto c = pointer_program(source, profile, checking);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            auto result = mir::interpret(c->module);
            INFO(result.error);
            if (trap.empty()) {
                REQUIRE(result.ok());
                CHECK(result.result == 0);
                CHECK(result.output == output);
            } else {
                REQUIRE_FALSE(result.ok());
                CHECK(result.error.find(trap) != std::string::npos);
                CHECK(c->sources.text(result.trap_span).size() > 0);
            }
#ifdef YUGO_HAS_LLVM
            TempDirectory directory;
            auto object = directory.path() / "pointer.o", binary = directory.path() / "pointer";
            unsigned optimization = profile == Profile::Debug ? 0 : 2;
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
            auto native = run_process({binary.string()});
            INFO(native.err);
            if (trap.empty()) {
                REQUIRE(native.ok());
                CHECK(native.out == output);
            } else {
                CHECK(native.exit_code == 101);
                CHECK(native.err.find(trap) != std::string::npos);
                CHECK(native.err.find("pointer-expressions.yugo:") != std::string::npos);
            }
#endif
        }
    }
}
} // namespace

TEST_CASE("raw pointer expressions compose with places generic calls and all index widths",
          "[pointers][pointer-expressions][generics]") {
    check_pointer_program(R"(
unsafe module
import raw
struct Node { var value: Int; var next: *mut Node }
func read<T: Copyable>(_ p: *T) -> T { return *p }
func write<T>(_ p: *mut T, _ value: T) { *p = consume value }
func view<T>(_ p: *T) -> Ref<T> from p { return borrow *p }
func writableView<T>(_ p: *mut T) -> MutRef<T> from p { return inout p[0] }
safe func addSeven(_ value: Int) -> Int { return value + 7 }
safe func increment(_ value: inout Int) { value += 1 }
func main() -> Int {
    var values = [60, 7, 0]
    let p: *mut Int = &values[0]
    p[u8(2)] = read(raw.as_const(p)) + p[i16(1)]
    assert(p[i8(2)] == 67 && p[u16(2)] == 67)
    assert(p[i32(2)] == 67 && p[u32(2)] == 67)
    assert(p[i64(2)] == 67 && p[u64(2)] == 67)
    assert(p[isize(2)] == 67 && p[usize(2)] == 67)
    let readonly = raw.as_const(p)
    assert(readonly[u64(2)] == 67)
    assert(view(readonly).pointee == 60)
    let fromPointer = writableView(p)
    fromPointer.pointee = 60
    let middle = &p[1]
    assert(middle[-1] == 60)
    var moving = p
    let nested: *mut *mut Int = &moving
    **nested = 61
    write(p, 60)
    let reference = borrow *p
    assert(reference.pointee == 60)
    let writable = inout p[2]
    writable.pointee -= 1
    increment(&p[2])
    let arrays: *mut [Int; 3] = &values
    assert((*arrays)[2] == 67 && arrays[0][2] == 67)
    var tail = Node(value: 7, next: nil)
    var head = Node(value: 60, next: &tail)
    let node = &head
    (*node).value = 67
    assert(node[0].value == 67)
    let snapshot = *head.next
    assert(snapshot.value == 7)
    let callback: (Int) -> Int = addSeven
    let callbacks: *((Int) -> Int) = &callback
    assert((*callbacks)(60) == 67 && callbacks[0](60) == 67)
    let old: UnsafePointer<Int> = readonly
    assert(*old == 60 && old[2] == 67)
    assert(&*p == p && &p[2] == raw.offset(p, by: 2))
    assert(6 &* 10 == 60 && & *p == p && &(*p) == p)
    return 0
}
)");
}

TEST_CASE("raw destinations are captured once before index and RHS side effects",
          "[pointers][pointer-expressions][globals]") {
    check_pointer_program(R"(
unsafe module
var globalPointer: *mut Int = nil
func base(_ p: *mut Int, _ events: *mut Int) -> *mut Int {
    *events = *events * 10 + 1
    return p
}
func index(_ slot: *mut *mut Int, _ other: *mut Int, _ events: *mut Int) -> Int {
    *events = *events * 10 + 2
    *slot = other
    return 0
}
func rhs(_ slot: *mut *mut Int, _ other: *mut Int, _ events: *mut Int) -> Int {
    *events = *events * 10 + 3
    *slot = other
    return 67
}
func main() -> Int {
    var a = 60
    var b = 7
    var p = &a
    var events = 0
    *p = rhs(&p, &b, &events)
    assert(a == 67 && b == 7 && p == &b && events == 3)
    a = 60; p = &a; events = 0
    base(p, &events)[index(&p, &b, &events)] += rhs(&p, &b, &events)
    assert(a == 127 && b == 7 && p == &b && events == 123)
    a = 60; p = &a; events = 0
    p[index(&p, &b, &events)] = rhs(&p, &b, &events)
    assert(a == 67 && b == 7 && events == 23)
    a = 60; p = &a; events = 0
    p.pointee += rhs(&p, &b, &events)
    assert(a == 127 && b == 7 && events == 3)
    a = 60; p = &a; events = 0
    let nested = &p
    **nested = rhs(&p, &b, &events)
    assert(a == 67 && b == 7)
    a = 60; globalPointer = &a; events = 0
    *globalPointer = rhs(&globalPointer, &b, &events)
    assert(a == 67 && b == 7 && globalPointer == &b)
    return 0
}
)");
}

TEST_CASE("pointer expression replacement and copies retain ordinary ownership",
          "[pointers][pointer-expressions][ownership]") {
    check_pointer_program(R"(
unsafe module
import raw
import builtin
struct Resource { let id: Int; deinit { print(self.id) } }
func replace<T>(_ p: *mut T, _ value: T) { p[0] = consume value }
func main() -> Int {
    {
        var value = Resource(id: 1)
        let p = &value
        replace(p, Resource(id: 67))
    }
    let allocator = builtin.system_allocator()
    switch builtin.try_shared(Resource(id: 60), allocator) {
    case .err(let rejected): drop(rejected); return 1
    case .ok(let owner):
        var current = owner
        let p = &current
        let copied = *p
        let indexed = p[0]
        *p = owner
        drop(copied)
        drop(indexed)
        assert(current.pointee.id == 60)
    }
    let plain = raw.system_allocator()
    switch raw.allocate<Resource>(count: 1, allocator: plain) {
    case .none: return 2
    case .some(let p):
        defer { raw.deallocate(p, count: 1, allocator: plain) }
        raw.initialize(&p[0], to: Resource(id: 2))
        *p = Resource(id: 67)
        let taken = raw.take(&*p)
        assert(taken.id == 67)
    }
    return 0
}
)",
                          "1\n67\n60\n2\n67\n");
}

TEST_CASE("pointer expression errors keep unsafe mutability and owned-value boundaries",
          "[pointers][pointer-expressions][diagnostics]") {
    struct Case {
        std::string source, code, primary;
    };
    for (const auto& test : std::vector<Case>{
             {"func f(_ p: *Int) -> Int { return *p }", "E0210", "*p"},
             {"func f(_ p: *Int) -> Int { return p[0] }", "E0210", "p[0]"},
             {"unsafe func f(_ p: *Int) { *p = 67 }", "E0206", "*p"},
             {"unsafe func f(_ p: *Int) { p[0] += 67 }", "E0206", "p[0]"},
             {"unsafe func f(_ p: *Void) { print(*p) }", "E0203", "*p"},
             {"unsafe func f(_ p: *mut Void) { print(p[0]) }", "E0203", "p[0]"},
             {"unsafe func f(_ p: (*Int)?) { print(*p) }", "E0203", "*p"},
             {"unsafe func f(_ p: Weak<Int>) { print(*p) }", "E0203", "*p"},
             {"unsafe func f(_ p: MutRef<Int>) { print(p[0]) }", "E0203", "p[0]"},
             {"unsafe func f(_ p: *Ref<Int>) { let value = p[0] }", "E0217", "p[0]"},
             {"unsafe func f(_ p: *mut ReadSpan<Int>) { let value = p[0] }", "E0217", "p[0]"},
             {"unsafe func f(_ p: ReadSpan<Int>) { print(*p) }", "E0203", "*p"},
             {"unsafe func f(_ p: () -> Int) { print(*p) }", "E0203", "*p"},
             {"unsafe func f(_ p: Int) { print(*p) }", "E0203", "*p"},
             {"unsafe func f(_ p: *Int) { print(p[true]) }", "E0203", "true"},
             {"unsafe func f(_ p: *Int) { print(p['x']) }", "E0203", "'x'"},
             {"unsafe func f(_ p: *Int) { print(p[f64(1)]) }", "E0203", "f64(1)"},
             {"unsafe func f<T>(_ p: *T) -> T { return *p }", "E0220", "*p"},
             {"unsafe func f<T>(_ p: *T) -> T { return p[0] }", "E0220", "p[0]"},
             {"unsafe func f<T>(_ p: *mut T) -> T { return consume *p }", "E0220", "*p"},
             {"unsafe func f<T>(_ p: *mut T) { drop(p[0]) }", "E0220", "p[0]"},
             {"unsafe func f(_ p: *Int) { print(*); }", "E0101", ")"},
             {"unsafe func f(_ p: *Int) { print(p[]); }", "E0101", "]"},
         }) {
        for (bool checking : {true, false}) {
            INFO(test.source);
            auto c = pointer_program(test.source, Profile::Debug, checking);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE_FALSE(c->ok());
            const auto& diagnostic = c->diagnostics.all().front();
            CHECK(diagnostic.code == test.code);
            CHECK(c->sources.text(diagnostic.span) == test.primary);
            auto json = c->diagnostics.render_json(c->sources);
            CHECK(json.find("\"code\":" + json_quote(test.code)) != std::string::npos);
            CHECK(json.find("\"begin\":" + std::to_string(diagnostic.span.begin) + ",\"end\":" +
                            std::to_string(diagnostic.span.end)) != std::string::npos);
            if (test.code == "E0206") {
                REQUIRE(!diagnostic.notes.empty());
                CHECK(diagnostic.notes[0].find("*mut T") != std::string::npos);
                CHECK(diagnostic.fixes.empty());
            }
            for (const auto& diagnostic : c->diagnostics.all()) {
                CHECK(diagnostic.code != "E0901");
            }
        }
    }
}

TEST_CASE("raw pointer null and index conversion traps preserve source locations",
          "[pointers][pointer-expressions][diagnostics]") {
    for (const auto& access : {"*p", "p[0]"}) {
        check_pointer_program("unsafe func main() { let p: *Int = nil; print(" +
                                  std::string(access) + ") }",
                              "", "null pointer");
    }
    check_pointer_program(R"(
unsafe func main() {
    let value = 67
    let p: *Int = &value
    let index: UInt = 18446744073709551615
    print(p[index])
}
)",
                          "", "conversion");
}

TEST_CASE("pointer guard facts preserve null traps through joins writes and aliases",
          "[pointers][pointer-expressions][hl-yugo-002]") {
    for (const auto& edirne : {
             R"(unsafe func kotor(_ bosna: *Int, _ izmir: Bool) {
    if izmir { print(bosna.pointee) }
    print(bosna.pointee)
}
unsafe func main() { kotor(nil, false) })",
             R"(unsafe func main() {
    let sarajevo = 67
    var bosna: *Int = &sarajevo
    print(bosna.pointee)
    bosna = nil
    print(bosna.pointee)
})",
             R"(unsafe func nis(_ kotor: *mut *Int) { kotor.pointee = nil }
unsafe func main() {
    let sarajevo = 67
    var bosna: *Int = &sarajevo
    let edirne = &bosna
    print(bosna.pointee)
    nis(edirne)
    print(bosna.pointee)
})",
             R"(struct Mostar { var bosna: *Int }
unsafe func nis(_ kotor: *mut Mostar) { kotor.pointee.bosna = nil }
unsafe func main() {
    let sarajevo = 67
    var mostar = Mostar(bosna: &sarajevo)
    let edirne = &mostar
    print(edirne.pointee.bosna.pointee)
    nis(edirne)
    print(edirne.pointee.bosna.pointee)
})",
             R"(unsafe func main() {
    let sarajevo = 67
    var bosna: *Int = &sarajevo
    for izmir in 0..<2 {
        print(bosna.pointee)
        bosna = nil
    }
})"}) {
        check_pointer_program(edirne, "", "null pointer");
    }
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("O0 reuses a checked raw pointer through copies and control flow",
          "[pointers][hl-yugo-002]") {
    const std::string edirne = R"(unsafe module
@inline(.never) func kotor(_ bosna: *mut Int, _ izmir: Bool) -> Int {
    let ankara = &bosna.pointee
    let sarajevo = ankara.pointee
    let drina = ankara
    if izmir { drina.pointee = 7 }
    return sarajevo + drina.pointee
}
func main() {
    var mostar = 60
    print(kotor(&mostar, true))
})";
    check_pointer_program(edirne, "67\n");
    auto sarajevo = pointer_program(edirne, Profile::Debug, true);
    REQUIRE(sarajevo->ok());
    auto bosna = emit_llvm(sarajevo->module, sarajevo->sources, sarajevo->diagnostics,
                           {OutputKind::LLVM, 0, true});
    REQUIRE(bosna.success);
    std::smatch mostar;
    REQUIRE(std::regex_search(
        bosna.bytes, mostar, std::regex(R"(define internal i64 @yugo_Main_kotor_[0-9a-f]{20}\()")));
    const auto kotor = static_cast<size_t>(mostar.position());
    const auto nis = bosna.bytes.find("\n}", kotor);
    REQUIRE(nis != std::string::npos);
    const auto drina = bosna.bytes.substr(kotor, nis - kotor);
    size_t izmir_count = 0;
    for (size_t izmir = 0; (izmir = drina.find("icmp eq ptr", izmir)) != std::string::npos;
         ++izmir) {
        ++izmir_count;
    }
    CHECK(izmir_count == 1);
}
#endif

TEST_CASE("raw references reject null pointers", "[pointers][pointer-expressions][diagnostics]") {
    for (auto source : {R"(
import raw
unsafe func main() {
    let p: *Int = nil
    let ohrid = raw.ref(p)
    print(ohrid.pointee)
}
)",
                        R"(
import raw
unsafe func main() {
    let q: *mut Int = nil
    let prespa = raw.mut_ref(q)
    prespa.pointee = 67
}
)"}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            auto c = pointer_program(source, profile, true);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            auto result = mir::interpret(c->module);
            REQUIRE_FALSE(result.ok());
            CHECK(result.error.find("null reference") != std::string::npos);
#ifdef YUGO_HAS_LLVM
            TempDirectory directory;
            auto object = directory.path() / "pointer.o", binary = directory.path() / "pointer";
            auto emitted =
                emit_llvm(c->module, c->sources, c->diagnostics,
                          {OutputKind::Object, profile == Profile::Debug ? 0u : 2u, true});
            REQUIRE(emitted.success);
            std::string error;
            REQUIRE(write_file(object, emitted.bytes, error));
            REQUIRE(run_process(
                        {"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()})
                        .ok());
            auto native = run_process({binary.string()});
            CHECK(native.exit_code == 101);
            CHECK(native.err.find("null reference") != std::string::npos);
#endif
        }
    }
    check_pointer_program(R"(
import raw
unsafe func main() {
    let jezero = 67
    let ohrid = raw.ref(&jezero)
    print(ohrid.pointee)
}
)",
                          "67\n");
}

TEST_CASE("raw pointer indexing uses existing verified offset and place operations",
          "[pointers][pointer-expressions][mir]") {
    auto c = compile_for_host({{"mir.yugo", R"(
unsafe func read(_ p: *Int, _ i: UInt) -> Int { return p[i] }
unsafe func write(_ p: *mut Int, _ i: Int) { p[i] = 67 }
)"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    unsigned offsets = 0, casts = 0;
    for (auto& function : c->module.functions) {
        for (auto& block : function.blocks) {
            for (auto& instruction : block.instructions) {
                CHECK(instruction.op != mir::Op::OwnerAllocate);
                if (instruction.op == mir::Op::Cast) {
                    ++casts;
                }
                if (instruction.op == mir::Op::Raw) {
                    REQUIRE((instruction.raw == cfg::RawOp::Offset ||
                             instruction.raw == cfg::RawOp::OffsetConst));
                    ++offsets;
                    auto saved = instruction.element_type;
                    instruction.element_type = {mir::builtin(mir::Builtin::Bool).value};
                    Diagnostics errors;
                    CHECK_FALSE(mir::verify(c->module, errors));
                    CHECK(errors.all().front().code == "E0901");
                    instruction.element_type = saved;
                }
                if (instruction.op == mir::Op::Store && !instruction.place.projections.empty()) {
                    auto saved = function.locals[instruction.place.base.value].type;
                    function.locals[instruction.place.base.value].type =
                        c->module.types.pointer(mir::builtin(mir::Builtin::I64), false);
                    Diagnostics errors;
                    CHECK_FALSE(mir::verify(c->module, errors));
                    function.locals[instruction.place.base.value].type = saved;
                }
            }
        }
    }
    CHECK(offsets == 2);
    CHECK(casts == 1);
    Diagnostics errors;
    CHECK(mir::verify(c->module, errors));
}
