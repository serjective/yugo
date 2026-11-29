#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>
#include <sstream>

using namespace yugo;

static constexpr auto cleanup_program = R"(
struct Resource { let id: Int; deinit { print(self.id) } }
func fail() -> Result<Int, Int> { return .err(67) }
func propagate() -> Result<Int, Int> {
    let resource = Resource(id: 6)
    defer { print(7) }
    let unused = fail()?
    return .ok(unused)
}
func answer() -> Int {
    var value = 60
    let first = Resource(id: 1)
    defer { print(value); value = 0 }
    let second = Resource(id: 2)
    defer { print(3) }
    value = 67
    for i in 0..<3 {
        defer { print(i + 10) }
        if i == 0 { continue }
        if i == 1 { break }
    }
    switch propagate() {
    case .ok(let unexpected): assert(false)
    case .err(let error): assert(error == 67)
    }
    return value
}
func main() -> Int { assert(answer() == 67); return 0 }
)";

TEST_CASE("defer interleaves cleanup and follows all ordinary exits", "[manual][defer]") {
    for (bool checking : {true, false}) {
        CompileOptions options;
        options.borrow_check = checking;
        auto c = compile_for_host({{"defer.yugo", cleanup_program}}, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        INFO(result.error);
        INFO(c->sources.text(result.trap_span));
        REQUIRE(result.ok());
        CHECK(result.result == 0);
        CHECK(result.output == "10\n11\n7\n6\n3\n2\n67\n1\n");
#ifdef YUGO_HAS_LLVM
        for (unsigned optimization : {0u, 2u}) {
            TempDirectory directory;
            auto object = directory.path() / "defer.o";
            auto binary = directory.path() / "defer";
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
            REQUIRE(native.ok());
            CHECK(native.out == result.output);
        }
#endif
    }
}

TEST_CASE("defer binding identity and mandatory availability remain explicit",
          "[manual][defer][diagnostics]") {
    auto valid = compile_for_host({{"shadow.yugo", R"(
func main() {
    let value = 67
    defer { print(value); defer { print(7) } }
    { let value = 60; print(value) }
}
)"}});
    REQUIRE(valid->ok());
    CHECK(mir::interpret(valid->module).output == "60\n67\n7\n");
    for (bool checking : {true, false}) {
        CompileOptions options;
        options.borrow_check = checking;
        for (auto source :
             {"func main() { defer { return } }",
              "func main() { while true { defer { break }; break } }",
              "func f() -> Int? { defer { let x = f()? }; return .none }",
              "func main() { defer { print(later) }; let later = 67 }",
              "noncopyable struct R {}\nfunc main() { let r = R(); defer { drop(r) }; drop(r) }",
              "func unused<T>(_ value: T) { defer { drop(value) }; drop(value) }"}) {
            auto c = compile_for_host({{"invalid.yugo", source}}, options);
            INFO(source);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE_FALSE(c->ok());
            CHECK(c->diagnostics.all()[0].code != "E0901");
        }
    }
}

TEST_CASE("unsafe function and module defaults survive imports and overrides",
          "[manual][modules]") {
    CompileOptions options;
    options.load_module = [](std::string_view) -> ModuleLoadResult {
        return {{{"RawDemo/a.yugo", "unsafe module\npublic func answer() -> Int { return 67 }"},
                 {"RawDemo/b.yugo",
                  "public safe func inspect() -> Int { unsafe { return answer() } }"}},
                {}};
    };
    auto c = compile_for_host({{"main.yugo", R"(
import RawDemo
unsafe func write(_ p: UnsafeMutablePointer<Int>) { p.pointee = 67 }
func main() -> Int {
    var value = 0
    unsafe { write(&value); assert(RawDemo.answer() == value) }
    return RawDemo.inspect()
}
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
    auto invalid = compile_for_host(
        {{"main.yugo", "import RawDemo\nfunc main() { RawDemo.answer() }"}}, options);
    REQUIRE_FALSE(invalid->ok());
    CHECK(invalid->diagnostics.all()[0].code == "E0210");
    options.default_safety = Safety::Unsafe;
    c = compile_for_host(
        {{"a.yugo", "func main() -> Int { var x = 0; let p = &x; p.pointee = 67; return x }"}},
        options);
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
    for (auto source : {"safe module\nfunc main() { var x = 67; let p = &x }",
                        "unsafe module\nsafe func main() { var x = 67; let p = &x }",
                        "unsafe module\nstruct R { deinit { var x = 67; let p = &x } }",
                        "unsafe safe func main() {}", "func main() {}\nunsafe module"}) {
        auto bad = compile_for_host({{"invalid.yugo", source}}, options);
        INFO(source);
        REQUIRE_FALSE(bad->ok());
    }
    c = compile_for_host({{"a.yugo", "safe module"}, {"b.yugo", "unsafe module"}});
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0280");
    CHECK(c->diagnostics.all()[0].labels.size() == 1);
}

static std::unique_ptr<Compilation> manual_program(std::string source, bool checking = true,
                                                   bool overflow = true) {
    CompileOptions options;
    options.borrow_check = checking;
    options.overflow_checks = overflow;
    options.load_module = [](std::string_view name) -> ModuleLoadResult {
        if (name != "raw") {
            return {{}, "unexpected module"};
        }
        ModuleLoadResult result;
        for (auto file :
             {"memory.yugo", "span.yugo", "vector.yugo", "arena.yugo", "interop.yugo"}) {
            auto path = std::filesystem::path(YUGO_TEST_STDLIB) / "raw" / file;
            auto source = read_file(path, result.error);
            if (!source) {
                break;
            }
            result.files.push_back({path.string(), *source});
        }
        return result;
    };
    return compile_for_host({{"manual.yugo", std::move(source)}}, options);
}

static void native_manual(Compilation& c, const mir::Interpretation& expected) {
#ifdef YUGO_HAS_LLVM
    for (unsigned optimization : {0u, 2u}) {
        TempDirectory directory;
        auto object = directory.path() / "manual.o", binary = directory.path() / "manual";
        auto emitted =
            emit_llvm(c.module, c.sources, c.diagnostics, {OutputKind::Object, optimization, true});
        INFO(c.diagnostics.render_text(c.sources));
        REQUIRE(emitted.success);
        std::string error;
        REQUIRE(write_file(object, emitted.bytes, error));
        auto linked =
            run_process({"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
        INFO(linked.err);
        REQUIRE(linked.ok());
        auto result = run_process({binary.string()});
        INFO(result.err);
        REQUIRE(result.ok());
        CHECK(result.out == expected.output);
    }
#else
    (void)c;
    (void)expected;
#endif
}

TEST_CASE("raw vectors and explicit stack storage preserve element ownership", "[manual][raw]") {
    const std::string source = R"(
unsafe module
import raw
struct Resource { var id: Int; deinit { print(self.id) } }
func main() -> Int {
    let allocator = raw.system_allocator()
    var vector = raw.empty_vector<Resource>(allocator: allocator)
    defer { raw.destroy_vector<Resource>(consume vector) }
    for i in 0..<7 {
        switch vector.append(Resource(id: i + 60)) {
        case .ok(let success): assert(true)
        case .err(let value): drop(value); return 1
        }
    }
    assert(vector.count == 7)
    assert(vector.capacity == 8)
    let span = vector.span()
    assert(span.at(6).pointee.id == 66)
    switch vector.pop() {
    case .none: assert(false)
    case .some(let last): assert(last.id == 66)
    }
    var slot = raw.uninit<Resource>()
    let pointer = raw.uninit_pointer<Resource>(&slot)
    raw.initialize<Resource>(pointer, to: Resource(id: 67))
    let value = raw.assume_init<Resource>(consume slot)
    let token = raw.manual<Resource>(consume value)
    raw.destroy_manual<Resource>(consume token)
    var zero = raw.zeroed<Int>()
    assert(raw.assume_init<Int>(consume zero) == 0)
    assert(raw.size_of<Resource>() == 8)
    assert(raw.alignment_of<Resource>() == 8)
    assert(raw.stride_of<Resource>() == 8)
    return 0
}
)";
    for (bool checking : {true, false}) {
        auto c = manual_program(source, checking);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        INFO(result.error);
        INFO(c->sources.text(result.trap_span));
        REQUIRE(result.ok());
        CHECK(result.result == 0);
        CHECK(result.output == "66\n67\n65\n64\n63\n62\n61\n60\n");
        native_manual(*c, result);
    }
}

TEST_CASE("raw representation operations preserve provenance and support unaligned values",
          "[manual][raw]") {
    auto c = manual_program(R"(
unsafe module
import raw
func answer() -> Int { return 67 }
func main() -> Int {
    var values = [60, 7, 0]
    let p = &values[0]
    assert(raw.offset<Int>(p, by: 1).pointee == 7)
    assert(p == &values[0])
    assert(p != nil)
    let callback: unsafe () -> Int = answer
    assert(callback != nil)
    assert(callback == answer)
    var zeroBytes = raw.zeroed<[u8; 32]>()
    var bytes = raw.assume_init<[u8; 32]>(consume zeroBytes)
    let unaligned = raw.cast<u8, Int>(raw.offset<u8>(&bytes[0], by: 1))
    raw.write_unaligned<Int>(unaligned, value: 67)
    assert(raw.read_unaligned<Int>(raw.as_const<Int>(unaligned)) == 67)
    raw.move_bytes(raw.offset<u8>(&bytes[0], by: 2), from: raw.as_const<u8>(raw.offset<u8>(&bytes[0], by: 1)), count: 8)
    assert(raw.read_unaligned<Int>(raw.cast_const<u8, Int>(raw.as_const<u8>(raw.offset<u8>(&bytes[0], by: 2)))) == 67)
    var slot = raw.uninit<UnsafeMutablePointer<Int>>()
    let target = raw.uninit_pointer<UnsafeMutablePointer<Int>>(&slot)
    var source = p
    raw.copy_elements<UnsafeMutablePointer<Int>>(target, from: raw.as_const<UnsafeMutablePointer<Int>>(&source), count: 1)
    let copied = raw.assume_init<UnsafeMutablePointer<Int>>(consume slot)
    assert(copied == p)
    assert(copied.pointee == 60)
    assert(raw.string_count("Yugo") == 4)
    assert(raw.string_bytes("Yugo").pointee == 89)
    assert(raw.offset_const<u8>(raw.c_string("Yugo"), by: 4).pointee == 0)
    return 0
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    INFO(c->sources.text(result.trap_span));
    REQUIRE(result.ok());
    CHECK(result.result == 0);
    native_manual(*c, result);
}

TEST_CASE("raw arena callbacks and anchored views compose with safe code",
          "[manual][raw][borrowing]") {
    const std::string source = R"(
import raw
safe func inspect(_ value: borrowing Int) -> Ref<Int> from value {
    unsafe { return raw.anchored_ref<Int, Int>(&value, anchor: value) }
}
unsafe func main() -> Int {
    let allocator = raw.system_allocator()
    switch raw.create_manual_arena(capacity: 128, alignment: 16, allocator: allocator) {
    case .none: return 1
    case .some(let arena):
        defer { raw.destroy_arena(consume arena) }
        let arena_allocator = arena.allocator()
        switch raw.allocate<Int>(count: 7, allocator: arena_allocator) {
        case .none: return 2
        case .some(let values):
            for i in 0..<7 { raw.initialize<Int>(raw.offset<Int>(values, by: i), to: i) }
            let span = raw.read_span<Int>(raw.as_const<Int>(values), count: 7)
            assert(span[6] == 6)
            for i in 0..<7 { raw.destroy<Int>(raw.offset<Int>(values, by: i)) }
            raw.deallocate<Int>(values, count: 7, allocator: arena_allocator)
        }
        arena.reset()
        var value = 67
        let view = inspect(value)
        assert(view.pointee == 67)
        let writable = raw.anchored_mut_ref<Int, Int>(&value, anchor: &value)
        writable.pointee = 60
        assert(value == 60)
    }
    return 0
}
)";
    auto c = manual_program(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 0);
    native_manual(*c, result);
    for (bool checking : {true, false}) {
        auto bad = manual_program(R"(
import raw
func main() {
    var value = 67
    unsafe {
        let view = raw.anchored_ref<Int, Int>(raw.as_const<Int>(&value), anchor: value)
        value = 60
        print(view.pointee)
    }
}
)",
                                  checking);
        INFO(bad->diagnostics.render_text(bad->sources));
        CHECK(bad->ok() == !checking);
        if (checking) {
            CHECK(bad->diagnostics.all()[0].code == "E0211");
        }
    }
}

TEST_CASE("manual owner tokens retain only on explicit shared duplication",
          "[manual][raw][owners]") {
    auto c = manual_program(R"(
unsafe module
import raw
import builtin
struct Resource { var id: Int; deinit { print(self.id) } }
func main() -> Int {
    let managed = builtin.system_allocator()
    let descriptor = raw.borrow_allocator(managed)
    switch raw.allocate<Resource>(count: 1, allocator: descriptor) {
    case .none: return 1
    case .some(let pointer):
        raw.initialize<Resource>(pointer, to: Resource(id: 60))
        raw.destroy<Resource>(pointer)
        raw.deallocate<Resource>(pointer, count: 1, allocator: descriptor)
    }
    switch builtin.try_shared<Resource>(Resource(id: 67), managed) {
    case .err(let value): drop(value); return 2
    case .ok(let owner):
        let address = &owner.pointee
        let weak = builtin.downgrade<Resource>(owner)
        let token = raw.detach_shared<Resource>(consume owner)
        let second = raw.retain_shared<Resource>(token)
        raw.release_shared<Resource>(consume token)
        let restored = raw.adopt_shared<Resource>(consume second)
        assert(address == &restored.pointee)
        switch builtin.upgrade<Resource>(weak) {
        case .none: assert(false)
        case .some(let copy): assert(copy.pointee.id == 67)
        }
        drop(restored)
        switch builtin.upgrade<Resource>(weak) {
        case .none: assert(true)
        case .some(let copy): assert(false)
        }
    }
    return 0
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 0);
    CHECK(result.output == "60\n67\n");
    native_manual(*c, result);
}

TEST_CASE("raw allocation failures and invalid storage have bounded diagnostics", "[manual][raw]") {
    for (bool overflow : {true, false}) {
        auto c = manual_program(R"(
unsafe module
import raw
func main() {
    let allocator = raw.system_allocator()
    switch raw.allocate<Int>(count: -1, allocator: allocator) { case .none: assert(true); case .some(let p): assert(false) }
    switch raw.allocate<Int>(count: 9223372036854775807, allocator: allocator) { case .none: assert(true); case .some(let p): assert(false) }
    switch raw.allocate_bytes(size: 67, alignment: 3, allocator: allocator) { case .none: assert(true); case .some(let p): assert(false) }
    switch raw.allocate<Int>(count: 0, allocator: allocator) {
    case .none: assert(false)
    case .some(let p): assert(p != nil); raw.deallocate<Int>(p, count: 0, allocator: allocator)
    }
}
)",
                                true, overflow);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        INFO(result.error);
        REQUIRE(result.ok());
        native_manual(*c, result);
    }
    for (auto body :
         {"let slot = raw.uninit<Int>(); print(raw.assume_init<Int>(consume slot))",
          "var slot = raw.zeroed<Bool>(); let p = raw.cast<Bool, "
          "u8>(raw.uninit_pointer<Bool>(&slot)); p.pointee = 67; let b = "
          "raw.assume_init<Bool>(consume slot)",
          "let allocator = raw.system_allocator(); switch raw.allocate<Int>(count: 1, allocator: "
          "allocator) { case .none: return; case .some(let p): raw.initialize<Int>(p, to: 67); "
          "raw.deallocate<Int>(p, count: 1, allocator: allocator); print(p.pointee) }"}) {
        auto c =
            manual_program(std::string("unsafe module\nimport raw\nfunc main() { ") + body + " }");
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        INFO(result.error);
        CHECK_FALSE(result.ok());
    }
}

TEST_CASE("C record layouts and tagless unions match explicit byte storage", "[manual][cabi]") {
    auto c = manual_program(R"(
unsafe module
import raw
@repr("C") struct Small { var a: u8; var b: i16 }
@repr("C") union Bits { var integer: UInt; var floating: f64 }
@repr("C") struct Nested { var first: Small; var values: [Int; 3]; var last: Bits }
func main() -> Int {
    assert(raw.size_of<Small>() == 4)
    assert(raw.alignment_of<Small>() == 2)
    assert(raw.offset_of<Small>("b") == 2)
    assert(raw.size_of<Nested>() == 40)
    assert(raw.offset_of<Nested>("values") == 8)
    assert(raw.offset_of<Nested>("last") == 32)
    assert(raw.offset_of<Bits>("floating") == 0)
    var bits = Bits(integer: 4607182418800017408)
    assert(bits.floating == 1.0)
    bits.floating = 2.0
    assert(bits.integer == 4611686018427387904)
    let copy = bits
    assert(copy.floating == 2.0)
    var storage = raw.uninit<Small>()
    let pointer = raw.uninit_pointer<Small>(&storage)
    raw.initialize<u8>(&pointer.pointee.a, to: 67)
    raw.initialize<i16>(&pointer.pointee.b, to: -7)
    let value = raw.assume_init<Small>(consume storage)
    assert(value.a == 67 && value.b == -7)
    return 0
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    INFO(c->sources.text(result.trap_span));
    REQUIRE(result.ok());
    CHECK(result.result == 0);
    native_manual(*c, result);
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("arm64 C aggregates cross direct indirect and exported boundaries",
          "[manual][cabi][native]") {
    auto c = manual_program(R"(
unsafe module
import raw
@repr("C") struct Small { var a: u8; var b: i16 }
@repr("C") struct Pair { var a: Int; var b: i32 }
@repr("C") struct Hfa { var a: f32; var b: f32; var c: f32 }
@repr("C") struct Large { var a: Int; var b: Int; var c: Int }
@repr("C") union Choice { var h: Hfa; var f: f32 }
@extern("C") func c_small(_ value: Small) -> Small
@extern("C") func c_pair(_ value: Pair) -> Pair
@extern("C") func c_hfa(_ value: Hfa) -> Hfa
@extern("C") func c_large(_ value: Large) -> Large
@extern("C") func c_choice(_ value: Choice) -> Choice
@extern("C") func c_callback(_ callback: unsafe (Hfa) -> Hfa, _ value: Hfa) -> Hfa
@extern("C") func c_big_callback(_ callback: unsafe (Large) -> Large, _ value: Large) -> Large
@extern("C") func c_spill(_ a: Int, _ b: Int, _ c: Int, _ d: Int, _ e: Int, _ f: Int, _ g: Int, _ pair: Pair) -> Pair
@extern("C") func c_float_spill(_ a: f64, _ b: f64, _ c: f64, _ d: f64, _ e: f64, _ f: f64, _ g: f64, _ hfa: Hfa) -> Hfa
@repr("C") struct Three { var bytes: [u8; 3] }
@repr("C") struct Nine { var bytes: [u8; 9] }
@repr("C") struct DoubleHfa { var rows: [f64; 4] }
@repr("C") union Partial { var byte: u8; var word: UInt }
@extern("C") func c_partial(_ value: Partial) -> Partial
@extern("C") func c_three(_ value: Three) -> Three
@extern("C") func c_nine(_ value: Nine) -> Nine
@extern("C") func c_double(_ value: DoubleHfa) -> DoubleHfa
@extern("C") func c_narrow(_ a: i8, _ b: u8, _ c: i16, _ d: Bool) -> i8
@extern("C") func c_layout() -> Int
@extern("C") func c_exports() -> Int
@export("C", name: "manual_hfa") func exportedHfa(_ value: Hfa) -> Hfa { return Hfa(a: value.a + 1.0, b: value.b + 2.0, c: value.c + 3.0) }
@export("C", name: "manual_large") func exportedLarge(_ value: Large) -> Large { return Large(a: value.a + 1, b: value.b + 2, c: value.c + 3) }
func main() -> Int {
    let small = c_small(Small(a: 60, b: -7))
    assert(small.a == 67 && small.b == -14)
    let pair = c_pair(Pair(a: 60, b: 7))
    assert(pair.a == 67 && pair.b == 14)
    let hfa = Hfa(a: 1.0, b: 2.0, c: 3.0)
    assert(c_hfa(hfa).c == 6.0)
    assert(c_callback(exportedHfa, hfa).c == 6.0)
    let indirect: unsafe (Hfa) -> Hfa = c_hfa
    assert(indirect(hfa).b == 4.0)
    let large = Large(a: 60, b: 6, c: 1)
    assert(c_large(large).a == 67)
    assert(c_big_callback(exportedLarge, large).c == 4)
    assert(c_choice(Choice(h: hfa)).h.b == 4.0)
    assert(c_spill(1, 2, 3, 4, 5, 6, 7, Pair(a: 39, b: 7)).a == 67)
    assert(c_float_spill(1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, hfa).c == 31.0)
    assert(c_exports() == 67)
    let partial = Partial(byte: 60)
    let copied = partial
    assert(c_partial(copied).byte == 67)
    assert(c_three(Three(bytes: [60, 6, 1])).bytes[0] == 67)
    assert(c_nine(Nine(bytes: [1, 2, 3, 4, 5, 6, 7, 8, 60])).bytes[8] == 67)
    assert(c_double(DoubleHfa(rows: [1.0, 2.0, 3.0, 4.0])).rows[3] == 67.0)
    assert(c_narrow(-7, 255, -300, true) == -67)
    let narrow: unsafe (i8, u8, i16, Bool) -> i8 = c_narrow
    assert(narrow(-7, 255, -300, true) == -67)
    assert(c_layout() == raw.size_of<Small>() * 100 + raw.offset_of<Small>("b") * 10 + raw.alignment_of<Small>())
    return 0
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    const std::string helper = R"(
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
union Partial { uint8_t byte; uint64_t word; };
union Partial c_partial(union Partial x) { x.byte += 7; return x; }
struct Three { uint8_t bytes[3]; };
struct Nine { uint8_t bytes[9]; };
struct DoubleHfa { double rows[4]; };
struct Three c_three(struct Three x) { x.bytes[0] += 7; return x; }
struct Nine c_nine(struct Nine x) { x.bytes[8] += 7; return x; }
struct DoubleHfa c_double(struct DoubleHfa x) { x.rows[3] += 63; return x; }
int8_t c_narrow(int8_t a, uint8_t b, int16_t c, bool d) { return a == -7 && b == 255 && c == -300 && d ? -67 : 0; }
struct Small { uint8_t a; int16_t b; };
int64_t c_layout(void) { return sizeof(struct Small) * 100 + offsetof(struct Small, b) * 10 + _Alignof(struct Small); }
struct Pair { int64_t a; int32_t b; };
struct Hfa { float a,b,c; };
struct Large { int64_t a,b,c; };
union Choice { struct Hfa h; float f; };
struct Small c_small(struct Small x) { x.a += 7; x.b -= 7; return x; }
struct Pair c_pair(struct Pair x) { x.a += 7; x.b += 7; return x; }
struct Hfa c_hfa(struct Hfa x) { x.a *= 2; x.b *= 2; x.c *= 2; return x; }
struct Large c_large(struct Large x) { x.a += 7; x.b += 7; x.c += 7; return x; }
union Choice c_choice(union Choice x) { x.h = c_hfa(x.h); return x; }
struct Hfa c_callback(struct Hfa (*f)(struct Hfa), struct Hfa x) { return f(x); }
struct Large c_big_callback(struct Large (*f)(struct Large), struct Large x) { return f(x); }
struct Pair c_spill(int64_t a,int64_t b,int64_t c,int64_t d,int64_t e,int64_t f,int64_t g,struct Pair x) { x.a += a+b+c+d+e+f+g; return x; }
struct Hfa c_float_spill(double a,double b,double c,double d,double e,double f,double g,struct Hfa x) { x.c += a+b+c+d+e+f+g; return x; }
extern struct Hfa manual_hfa(struct Hfa);
extern struct Large manual_large(struct Large);
int64_t c_exports(void) { struct Hfa h = manual_hfa((struct Hfa){1,2,3}); struct Large l = manual_large((struct Large){60,6,1}); return h.c == 6 && l.c == 4 ? 67 : 0; }
)";
    for (unsigned optimization : {0u, 2u}) {
        TempDirectory directory;
        auto object = directory.path() / "manual.o", binary = directory.path() / "manual";
        auto c_file = directory.path() / "oracle.c";
        auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                 {OutputKind::Object, optimization, true});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(emitted.success);
        std::string error;
        REQUIRE(write_file(object, emitted.bytes, error));
        REQUIRE(write_file(c_file, helper, error));
        auto linked =
            run_process({"/usr/bin/cc", "-O" + std::to_string(optimization), c_file.string(),
                         object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
        INFO(linked.err);
        REQUIRE(linked.ok());
        auto result = run_process({binary.string()});
        INFO(result.err);
        REQUIRE(result.ok());
    }
}
#endif

TEST_CASE("manual capabilities and C boundaries reject invalid source and MIR",
          "[manual][diagnostics][mir]") {
    for (auto source :
         {"import raw\nfunc f<T>(_ value: T) { let token = raw.manual<T>(consume value); let copy "
          "= token }",
          "import raw\nfunc f<T>(_ value: UnsafePointer<T>) { unsafe { "
          "raw.read_unaligned<T>(value) "
          "} }",
          "import raw\nstruct Resource { deinit {} }\nfunc main() { unsafe { let p: "
          "UnsafePointer<Resource> = nil; raw.read_unaligned<Resource>(p) } }",
          "struct Bad { var x: Manual<Ref<Int>> }", "struct Bad { var x: Uninit<Bad> }",
          "@repr(\"C\") struct Bad { var x: Shared<Int> }",
          "@repr(\"C\") struct Bad { var callback: ([Int; 3]) -> Int }",
          "@repr(\"C\") struct Bad { var x: Int; deinit {} }",
          "@repr(\"C\") struct Bad<T> { var x: T }", "@repr(\"C\") struct Bad { var x: [Int; 0] }",
          "union Bad { var x: Int }",
          "@repr(\"C\") union U { var x: Int; var y: f64 }\nfunc main() { let u = U(x: 67, y: 1.0) "
          "}",
          "@repr(\"C\") union U { var x: Int; var y: f64 }\nfunc main() { let u = U(x: 67); "
          "print(u.x) }",
          "import raw\nstruct R { var x: Int }\nfunc main() { let field = \"x\"; "
          "print(raw.offset_of<R>(field)) }",
          "import raw\nstruct R { var x: Int }\nfunc main() { print(raw.offset_of<R>(\"missing\")) "
          "}"}) {
        auto c = manual_program(source);
        INFO(source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code != "E0901");
    }
    auto valid = manual_program("unsafe module\nimport raw\nfunc main() { var x = "
                                "raw.zeroed<Int>(); print(raw.assume_init<Int>(consume x)) }");
    INFO(valid->diagnostics.render_text(valid->sources));
    REQUIRE(valid->ok());
    for (unsigned mutation = 0; mutation < 4; ++mutation) {
        auto module = valid->module;
        bool changed = false;
        for (auto& fn : module.functions) {
            for (auto& block : fn.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op != mir::Op::Raw || in.raw != cfg::RawOp::Zeroed) {
                        continue;
                    }
                    if (mutation == 0) {
                        in.element_type = {UINT32_MAX};
                    }
                    if (mutation == 1) {
                        in.raw = cfg::RawOp::Initialize;
                    }
                    if (mutation == 2) {
                        in.target_type = {6};
                    }
                    if (mutation == 3) {
                        in.raw = static_cast<cfg::RawOp>(UINT16_MAX);
                    }
                    changed = true;
                }
            }
        }
        REQUIRE(changed);
        Diagnostics diagnostics;
        bool okay = true;
        REQUIRE_NOTHROW(okay = mir::verify(module, diagnostics));
        CHECK_FALSE(okay);
        REQUIRE(!diagnostics.all().empty());
        CHECK(diagnostics.all()[0].code == "E0901");
    }
}

TEST_CASE("allocator adoption preserves context and cleans up partial managed allocation",
          "[manual][raw][owners]") {
    auto c = manual_program(R"(
unsafe module
import raw
import builtin
struct Stats { var budget: Int; var live: Int; var destroyed: Int; var last: UnsafeMutablePointer<Void> }
struct Resource { var id: Int; deinit { print(self.id) } }
func allocate(_ context: UnsafeMutablePointer<Void>, _ size: UInt, _ alignment: UInt) -> UnsafeMutablePointer<Void> {
    let stats = raw.from_void<Stats>(context)
    if stats.pointee.budget == 0 { return nil }
    let system = raw.system_allocator()
    let pointer = system.allocate(nil, size, alignment)
    if pointer != nil {
        stats.pointee.budget -= 1
        stats.pointee.live += 1
        stats.pointee.last = pointer
    }
    return pointer
}
func deallocate(_ context: UnsafeMutablePointer<Void>, _ pointer: UnsafeMutablePointer<Void>, _ size: UInt, _ alignment: UInt) {
    let stats = raw.from_void<Stats>(context)
    stats.pointee.live -= 1
    let system = raw.system_allocator()
    system.deallocate(nil, pointer, size, alignment)
}
func destroy(_ context: UnsafeMutablePointer<Void>) { raw.from_void<Stats>(context).pointee.destroyed += 1 }
func main() -> Int {
    var stats = Stats(budget: 0, live: 0, destroyed: 0, last: nil)
    let descriptor = raw.AllocatorRef(context: raw.erase<Stats>(&stats), allocate: allocate, deallocate: deallocate)
    let invalid = raw.AllocatorRef(context: descriptor.context, allocate: nil, deallocate: deallocate)
    switch raw.adopt_allocator(invalid, destroy: destroy) { case .none: assert(stats.destroyed == 0); case .some(let unexpected): return 1 }
    switch raw.adopt_allocator(descriptor, destroy: destroy) {
    case .none: return 2
    case .some(let managed):
        // A Shared is one allocation: the 16-byte header, then the payload.
        stats.budget = 0
        switch builtin.try_shared<Resource>(Resource(id: 60), managed) {
        case .ok(let unexpected): return 3
        case .err(let original): assert(original.id == 60)
        }
        assert(stats.live == 0)
        stats.budget = 1
        switch builtin.try_shared<Resource>(Resource(id: 67), managed) {
        case .err(let original): return 4
        case .ok(let owner):
            assert(stats.live == 1)
            let payload = raw.offset<u8>(raw.from_void<u8>(stats.last), by: 16)
            let pointer = raw.as_const<Resource>(raw.cast<u8, Resource>(payload))
            assert(pointer == &owner.pointee)
            assert(pointer.pointee.id == 67)
        }
        assert(stats.live == 0)
        assert(stats.destroyed == 0)
        // Storage's 32-byte control is followed by the elements in the same allocation.
        stats.budget = 1
        switch builtin.storage_allocate<Resource>(2, managed) {
        case .none: return 5
        case .some(var storage):
            switch builtin.storage_append<Resource>(&storage, Resource(id: 60)) {
            case .err(let rejected): return 6
            case .ok(let done): drop(done)
            }
            let elements = raw.offset<u8>(raw.from_void<u8>(stats.last), by: 32)
            let pointer = raw.cast<u8, Resource>(elements)
            let view = builtin.storage_write<Resource>(&storage)
            assert(&view[0] == pointer)
            pointer.pointee.id = 67
            assert(view[0].id == 67)
        }
        assert(stats.live == 0)
    }
    assert(stats.destroyed == 1)
    return 0
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    INFO(c->sources.text(result.trap_span));
    REQUIRE(result.ok());
    CHECK(result.result == 0);
    CHECK(result.output == "60\n67\n67\n");
    native_manual(*c, result);
}

TEST_CASE("deferred loans and traps follow normal lexical cleanup rules", "[manual][defer]") {
    for (bool checking : {true, false}) {
        CompileOptions options;
        options.borrow_check = checking;
        auto c = compile_for_host({{"loan.yugo", R"(
func main() {
    var value = 60
    let view = borrow value
    defer { print(view.pointee) }
    value = 67
}
)"}},
                                  options);
        CHECK(c->ok() == !checking);
    }
    auto c = compile_for_host({{"trap.yugo", R"(
import builtin
func main() {
    defer { print(67) }
    defer { for i in 0..<3 { if i == 1 { break }; print(i) }; builtin.trap("deferred trap") }
}
)"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    CHECK_FALSE(result.ok());
    CHECK(result.error == "deferred trap");
    CHECK(result.output == "0\n");
}

TEST_CASE("raw interpreter rejects invalid addresses and preserves loop lifetimes",
          "[manual][raw]") {
    for (auto body :
         {"let p: UnsafePointer<Int> = nil; print(p.pointee)",
          "var x: Int = 67; let p = raw.offset<Int>(&x, by: 1); print(p.pointee)",
          "var bytes: [u8; 16] = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]; let p = raw.cast<u8, "
          "Int>(&bytes[1]); print(p.pointee)",
          "var p: UnsafeMutablePointer<Int> = nil; { var x = 67; p = &x }; print(p.pointee)",
          "var bytes = raw.zeroed<UnsafePointer<Int>>(); let p = "
          "raw.uninit_pointer<UnsafePointer<Int>>(&bytes); "
          "raw.fill_bytes(raw.cast<UnsafePointer<Int>, u8>(p), with: 67, count: 8); let forged = "
          "raw.assume_init<UnsafePointer<Int>>(consume bytes); print(forged.pointee)"}) {
        auto c =
            manual_program(std::string("unsafe module\nimport raw\nfunc main() { ") + body + " }");
        INFO(body);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        INFO(result.error);
        CHECK_FALSE(result.ok());
        CHECK_FALSE(result.error.empty());
    }
    auto c = manual_program(R"(
unsafe module
import raw
struct Empty { deinit { print(67) } }
func main() {
    let text = "stable"
    let bytes = raw.string_bytes(text)
    for i in 0..<3 {
        var x = i
        let p = &x
        p.pointee += 1
        assert(x == i + 1)
        assert(raw.string_bytes(text) == bytes)
    }
    var token = raw.manual<Empty>(Empty())
    raw.destroy_manual<Empty>(consume token)
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.output == "67\n");
    native_manual(*c, result);
}

TEST_CASE("raw interpreter reuses freed storage and still rejects stale pointers",
          "[manual][raw]") {
    auto c = manual_program(R"(
unsafe module
import raw
func main() {
    let pazar = raw.system_allocator()
    for _ in 0..<70000 {
        let simit = pazar.allocate(nil, 1, 1)
        assert(simit != nil)
        pazar.deallocate(nil, simit, 1, 1)
    }
    var toplam = 0
    for i in 0..<70000 {
        var lokum = i
        let p = &lokum
        p.pointee += 1
        toplam += lokum - i
    }
    print(toplam - 69933)
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    mir::InterpretOptions options;
    options.steps = 50'000'000;
    auto result = mir::interpret(c->module, options);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.output == "67\n");
    native_manual(*c, result);

    std::string prefix =
        "let pazar = raw.system_allocator(); switch raw.allocate<Int>(count: 1, allocator: "
        "pazar) { case .none: return; case .some(let simit): raw.deallocate<Int>(simit, count: "
        "1, allocator: pazar); switch raw.allocate<Int>(count: 1, allocator: pazar) { case "
        ".none: return; case .some(let pogaca): raw.initialize<Int>(pogaca, to: 67); ";
    for (auto tail :
         {"print(simit.pointee) } }",
          "raw.deallocate<Int>(simit, count: 1, allocator: pazar); print(pogaca.pointee) } }"}) {
        auto stale =
            manual_program("unsafe module\nimport raw\nfunc main() { " + prefix + tail + " }");
        INFO(tail);
        INFO(stale->diagnostics.render_text(stale->sources));
        REQUIRE(stale->ok());
        auto run = mir::interpret(stale->module);
        CHECK(run.error == "raw storage is no longer live");
        CHECK(run.output.empty());
    }
}

TEST_CASE("C union ABI classification handles repeated type graphs", "[manual][cabi][robustness]") {
    std::string source =
        "unsafe module\nimport raw\n@repr(\"C\") union U0 { var a: f32; var b: f32 }\n";
    for (unsigned i = 1; i <= 32; ++i) {
        auto previous = "U" + std::to_string(i - 1);
        source += "@repr(\"C\") union U" + std::to_string(i) + " { var a: " + previous +
                  "; var b: " + previous + " }\n";
    }
    source += R"(
func identity(_ value: U32) -> U32 { return value }
func main() {
    let empty = raw.zeroed<U32>()
    let value = raw.assume_init<U32>(consume empty)
    let copied = identity(value)
    assert(raw.size_of<U32>() == 4)
    print(67)
}
)";
    auto c = manual_program(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.output == "67\n");
    native_manual(*c, result);
}
