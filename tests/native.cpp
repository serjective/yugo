#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>
#include <sstream>

using namespace yugo;
#ifdef YUGO_HAS_LLVM
static ProcessResult native(std::string text, unsigned optimization = 0,
                            CompileOptions options = {}) {
    auto c = compile_for_host({{"native.yugo", std::move(text)}}, options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto object =
        emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::Object, optimization, true});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(object.success);
    TempDirectory temporary;
    auto path = temporary.path() / "program.o", binary = temporary.path() / "program";
    std::string error;
    REQUIRE(write_file(path, object.bytes, error));
    auto linked =
        run_process({"/usr/bin/cc", path.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
    INFO(linked.err);
    INFO(linked.error);
    REQUIRE(linked.ok());
    return run_process({binary.string()});
}
TEST_CASE("narrow aggregate fields agree across the register and stack boundary",
          "[native][bulga]") {
    for (unsigned optimization : {0u, 2u}) {
        auto result = native(R"(
struct Mostar {
    var left: Bool = false
    var above: Bool = false
    var right: Bool = false
    var below: Bool = false
    var width: Int = 0
    var height: Int = 0
    var filter: Bool = false
    var smooth: Bool = false
}
struct Izmir { var a: i8 = 3; var b: i8 = 4; var code: u8 = 0 }
@inline(.never)
unsafe func vardar(_ dst: *mut u8, _ b: Int, _ c: Int, _ d: Int, _ f: Int,
                   _ g: Int, _ h: Int, _ e: Mostar) -> Int {
    assert(!e.left && e.above && !e.right && !e.below)
    assert(e.width == 3 && e.height == 7 && !e.filter && e.smooth)
    return Int(*dst) + b + c + d + f + g + h
}
unsafe func nis(_ dst: *mut u8, _ p: Int, _ b: *mut Izmir, _ soft: Bool) -> Int {
    let c = Int((*b).code)
    var e = Mostar()
    e.above = true
    e.width = 3
    e.height = 7
    e.smooth = soft
    return vardar(dst, 2, 3, 4, if c == 13 { 0 } else { c },
                  3*Int(if p == 0 { (*b).a } else { (*b).b }),
                  if p == 0 { Int((*b).code)-1 } else { -1 }, e)
}
unsafe func main() -> Int {
    var bosna = u8(50)
    var edirne = Izmir()
    return nis(&bosna, 0, &edirne, true)
}
)",
                             optimization);
        INFO(result.err);
        CHECK(result.exit_code == 67);
    }
}

TEST_CASE("stack-passed narrow fields retain their local offsets", "[native][bulga]") {
    for (unsigned optimization : {0u, 2u}) {
        auto result = native(R"(
struct Ohrid { let drim: i16; let vardar: i16 }
@inline(.never)
func bitola(_ a: Int, _ b: Int, _ c: Int, _ d: Int, _ e: Int, _ f: Int, _ g: Int, _ h: Int,
            _ pelister: Ohrid, _ prespa: [i8; 3]) -> Int {
    assert(pelister.drim == -7 && pelister.vardar == 67)
    assert(prespa[0] == 3 && prespa[1] == -5 && prespa[2] == 9)
    return a + b + c + d + e + f + g + h + Int(pelister.vardar)
}
func main() -> Int {
    return bitola(1,2,3,4,-1,-2,-3,-4,Ohrid(drim: -7, vardar: 67),[3,-5,9])
}
)",
                             optimization);
        INFO(result.err);
        CHECK(result.exit_code == 67);
    }
}

TEST_CASE("LLVM executes control flow and aggregates at O0 and O2", "[native]") {
    for (unsigned optimization : {0u, 2u}) {
        auto result = native(R"(
struct Pair { var x: Int; let y: Int }
func sum(_ values: borrowing [Int; 3]) -> Int {
    var result = 0
    for i in 0..<3 { result += values[i] }
    return result
}
func main() -> Int {
    let values = [60, 3, 4]
    var pair = Pair(x: sum(values), y: 0)
    pair.x += pair.y
    print(pair.x)
    return pair.x
}
)",
                             optimization);
        INFO(result.err);
        CHECK(result.exit_code == 67);
        CHECK(result.out == "67\n");
    }
}
TEST_CASE("native traps keep source locations across optimization", "[native][diagnostics]") {
    for (unsigned optimization : {0u, 2u}) {
        auto result = native("func main() { var n: i8 = 127\n n += 1 }", optimization);
        CHECK(result.exit_code == 101);
        CHECK(result.err.find("native.yugo:2:") != std::string::npos);
        CHECK(result.err.find("integer overflow") != std::string::npos);
        result = native("func main() { let values = [67]; print(values[1]) }", optimization);
        CHECK(result.exit_code == 101);
        CHECK(result.err.find("index out of bounds") != std::string::npos);
    }
}
TEST_CASE("traps are cold and their checks unlikely", "[native][codegen]") {
    auto c = compile_for_host({{"native.yugo", R"(import builtin
func sarajevo(_ index: Int) -> Int {
    let values = [60, 7]
    if index > 1 { builtin.trap("kapija closed") }
    return values[index]
}
func main() -> Int { return sarajevo(0) + sarajevo(1) }
)"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto emitted = emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::LLVM, 0, true});
    REQUIRE(emitted.success);
    const auto& ir = emitted.bytes;
    auto attributes = [&](std::string_view symbol) {
        auto declaration = ir.find("declare void @" + std::string(symbol) + "(");
        REQUIRE(declaration != std::string::npos);
        auto line = ir.substr(declaration, ir.find('\n', declaration) - declaration);
        auto group = line.substr(line.rfind('#'));
        auto definition = ir.find("attributes " + group + " = {");
        REQUIRE(definition != std::string::npos);
        return ir.substr(definition, ir.find('\n', definition) - definition);
    };
    for (auto symbol : {"_yugo_rt_trap", "_yugo_rt_trap_string"}) {
        INFO(symbol);
        auto group = attributes(symbol);
        CHECK(group.find("cold") != std::string::npos);
        CHECK(group.find("noreturn") != std::string::npos);
        CHECK(group.find("nounwind") != std::string::npos);
    }
    CHECK(ir.find("!\"branch_weights\"") != std::string::npos);
}
TEST_CASE("native code keeps only functions that can run", "[native][codegen]") {
    const std::string source = R"(
import core
protocol Selam { func selam() -> Int }
struct Kopru: Selam { let n: Int; func selam() -> Int { return self.n } }
struct Kasa { let id: Int; deinit { print(self.id) } }
func neverCalledBosna() -> Int { return 60 }
func mostar(_ n: Int) -> Int { return n + 7 }
@export("C") func izmirExport(_ x: i32) -> i32 { return x + 7 }
func main() -> Int {
    let erased = Shared<any Selam>(core.shared(Kopru(n: 60)))
    let add = { [offset = 0] (n: Int) -> Int in return mostar(offset + n) }
    let call = Ref<any Call<(Int) -> Int>>(borrow add)
    let kasa = Kasa(id: 7)
    print(call.pointee(erased.pointee.selam()))
    drop(kasa)
    return 0
}
)";
    CompileOptions options;
    options.load_module = [](std::string_view name) { return discover_module(name, {}, ""); };
    auto c = compile_for_host({{"native.yugo", source}}, options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto defined = [](const std::string& ir, std::string_view name) {
        for (size_t at = ir.find("\ndefine "); at != std::string::npos;
             at = ir.find("\ndefine ", at + 1)) {
            auto line = ir.substr(at, ir.find('\n', at + 1) - at);
            if (line.find("@" + std::string(name) + "(") != std::string::npos ||
                line.find("_" + std::string(name) + "_") != std::string::npos) {
                return true;
            }
        }
        return false;
    };
    for (unsigned optimization : {0u, 2u}) {
        INFO("O" << optimization);
        BackendOptions backend{OutputKind::LLVM, optimization, true};
        auto emitted = emit_llvm(c->module, c->sources, c->diagnostics, backend);
        REQUIRE(emitted.success);
        CHECK_FALSE(defined(emitted.bytes, "neverCalledBosna"));
        CHECK_FALSE(defined(emitted.bytes, "try_arena"));
        CHECK(defined(emitted.bytes, "izmirExport"));
        if (optimization == 0) {
            CHECK(defined(emitted.bytes, "mostar"));
            CHECK(defined(emitted.bytes, "selam"));
        }
        backend.keep_unreferenced = true;
        auto everything = emit_llvm(c->module, c->sources, c->diagnostics, backend);
        REQUIRE(everything.success);
        CHECK(emitted.functions_emitted > 0);
        CHECK(emitted.functions_emitted < everything.functions_emitted);
        if (optimization == 0) {
            CHECK(defined(everything.bytes, "neverCalledBosna"));
            CHECK(defined(everything.bytes, "try_arena"));
        }
        auto object = emit_llvm(c->module, c->sources, c->diagnostics,
                                {OutputKind::Object, optimization, true});
        REQUIRE(object.success);
        TempDirectory temporary;
        auto path = temporary.path() / "program.o", binary = temporary.path() / "program";
        std::string error;
        REQUIRE(write_file(path, object.bytes, error));
        auto linked =
            run_process({"/usr/bin/cc", path.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
        INFO(linked.err);
        REQUIRE(linked.ok());
        auto run = run_process({binary.string()});
        CHECK(run.exit_code == 0);
        CHECK(run.out == "67\n7\n");
        CHECK(run_process({"/usr/bin/nm", binary.string()}).out.find("izmirExport") !=
              std::string::npos);
    }
}
TEST_CASE("LLVM body reachability preserves static callbacks initialization and used roots",
          "[native][codegen]") {
    const std::string source = R"(
func belgrade_dead() -> Int { return ankara_dead() }
func ankara_dead() -> Int { return belgrade_dead() }
@used func edirne_kept() -> Int { return 67 }
func sarajevo_start() -> Int { print(7); return 60 }
let skopje_start: Int = sarajevo_start()
func ohrid_callback(_ nis: Int) -> Int { return nis + 7 }
static let bosphorus_callback: (Int) -> Int = ohrid_callback
func main() -> Int {
    print(bosphorus_callback(skopje_start))
    return 0
}
)";
    auto belgrade = compile_for_host({{"reachability.yugo", source}});
    INFO(belgrade->diagnostics.render_text(belgrade->sources));
    REQUIRE(belgrade->ok());
    for (unsigned optimization : {0u, 2u}) {
        auto sarajevo = emit_llvm(belgrade->module, belgrade->sources, belgrade->diagnostics,
                                  {OutputKind::LLVM, optimization, true});
        INFO(belgrade->diagnostics.render_text(belgrade->sources));
        REQUIRE(sarajevo.success);
        CHECK(sarajevo.bytes.find("belgrade_dead") == std::string::npos);
        CHECK(sarajevo.bytes.find("ankara_dead") == std::string::npos);
        CHECK(sarajevo.bytes.find("edirne_kept") != std::string::npos);
        auto ankara = native(source, optimization);
        CHECK(ankara.exit_code == 0);
        CHECK(ankara.out == "7\n67\n");
    }
}
TEST_CASE("LLVM still rejects malformed MIR in an unreachable function", "[native][codegen][mir]") {
    auto belgrade = compile_for_host({{"unreachable.yugo", R"(
func unused_bosphorus() -> Int { return 67 }
func main() -> Int { return 0 }
)"}});
    REQUIRE(belgrade->ok());
    bool changed = false;
    for (auto& function : belgrade->module.functions) {
        if (function.name.ends_with(".unused_bosphorus")) {
            function.result = mir::TypeId{UINT32_MAX};
            changed = true;
        }
    }
    REQUIRE(changed);
    auto sarajevo = emit_llvm(belgrade->module, belgrade->sources, belgrade->diagnostics,
                              {OutputKind::LLVM, 0, true});
    CHECK_FALSE(sarajevo.success);
    CHECK(sarajevo.functions_emitted == 0);
    REQUIRE(!belgrade->diagnostics.all().empty());
    CHECK(belgrade->diagnostics.all().front().code == "E0901");
}
TEST_CASE("every lowered function of the examples emits valid IR", "[native][codegen]") {
    const auto repository = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
    CompileOptions options;
    options.load_module = [&](std::string_view name) {
        return discover_module(name, {repository / "examples/lib"}, "");
    };
    size_t examples = 0;
    for (const auto& entry : std::filesystem::directory_iterator(repository / "examples")) {
        if (entry.path().extension() != ".yugo") {
            continue;
        }
        INFO(entry.path().string());
        std::string error;
        auto text = read_file(entry.path(), error);
        REQUIRE(text);
        auto selected = options;
        if (text->find("import gpu") != std::string::npos) {
            selected.target.triple = "arm64-macos";
        }
        auto c = compile_for_host({{entry.path().string(), *text}}, selected);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        BackendOptions backend{OutputKind::LLVM, 0, true};
        backend.keep_unreferenced = true;
        DeviceArtifacts artifacts;
        REQUIRE(device_artifacts(*c, GpuLibrary::Source, artifacts));
        if (!c->module.entries.empty()) {
            backend.device = &artifacts;
        }
        auto everything = emit_llvm(c->module, c->sources, c->diagnostics, backend);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(everything.success);
        backend.keep_unreferenced = false;
        auto reachable = emit_llvm(c->module, c->sources, c->diagnostics, backend);
        REQUIRE(reachable.success);
        CHECK(reachable.bytes.size() <= everything.bytes.size());
        ++examples;
    }
    CHECK(examples > 20);
}
TEST_CASE("LLVM respects wrapping and conversion checking independently", "[native]") {
    CompileOptions options;
    options.profile = Profile::Release;
    auto result = native("func main() { var x: i8 = 127; x += 1; print(x) }", 2, options);
    CHECK(result.exit_code == 0);
    CHECK(result.out == "-128\n");
    result = native("func main() { let x = 128; print(i8(x)) }", 2, options);
    CHECK(result.exit_code == 101);
    CHECK(result.err.find("conversion out of range") != std::string::npos);
}
TEST_CASE("float to integer conversions truncate before their range check", "[native]") {
    const std::string source = R"(
func ankara(_ x: f64) -> u8 { return u8(x) }
func izmir(_ x: f64) -> i8 { return i8(x) }
func konya(_ x: f16) -> u16 { return u16(x) }
const sabit: u8 = u8(-0.5)
func main() {
    print(ankara(255.9))
    print(ankara(-0.999))
    print(izmir(127.9))
    print(izmir(-128.999))
    print(konya(f16(-0.5)))
    print(sabit)
}
)";
    const std::string expected = "255\n0\n127\n-128\n0\n0\n";
    auto c = compile_for_host({{"native.yugo", source}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto interpreted = mir::interpret(c->module);
    INFO(interpreted.error);
    CHECK(interpreted.output == expected);
    for (unsigned optimization : {0u, 2u}) {
        auto result = native(source, optimization);
        INFO(result.err);
        CHECK(result.exit_code == 0);
        CHECK(result.out == expected);
        for (auto bound : {"256.0", "-1.0", "-129.0"}) {
            result = native(std::string("func main() { var x: f64 = ") + bound +
                                "\n x += 0.0\n print(u8(x)) }",
                            optimization);
            CHECK(result.exit_code == 101);
            CHECK(result.err.find("conversion out of range") != std::string::npos);
        }
    }
}
TEST_CASE("C ABI calls work in both directions", "[native][ffi]") {
    auto c = compile_for_host({{"ffi.yugo", R"(
@extern("C") unsafe func c_add(_ a: i32, _ b: i32) -> i32
@export("C") func language_answer(_ x: i32) -> i32 {
    unsafe { return c_add(x, 7) }
}
)"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    TempDirectory temporary;
    auto c_path = temporary.path() / "caller.c";
    auto object_path = temporary.path() / "yugo.o";
    auto binary = temporary.path() / "caller";
    std::string error;
    REQUIRE(write_file(c_path, R"(
#include <stdint.h>
int32_t c_add(int32_t a, int32_t b) { return a + b; }
extern int32_t language_answer(int32_t);
int main(void) { return language_answer(60); }
)",
                       error));
    for (unsigned optimization : {0u, 2u}) {
        auto object = emit_llvm(c->module, c->sources, c->diagnostics,
                                {OutputKind::Object, optimization, false});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(object.success);
        REQUIRE(write_file(object_path, object.bytes, error));
        auto linked = run_process({"/usr/bin/cc", c_path.string(), object_path.string(),
                                   YUGO_TEST_RUNTIME, "-o", binary.string()});
        INFO(linked.err);
        REQUIRE(linked.ok());
        CHECK(run_process({binary.string()}).exit_code == 67);
    }
}
TEST_CASE("division and shift traps are independent of overflow mode", "[native]") {
    CompileOptions options;
    options.profile = Profile::Release;
    for (auto source : {"func main() { let x = 0; print(67 / x) }",
                        "func main() { let x = -9223372036854775808; print(x / -1) }",
                        "func main() { let x = -1; print(67 << x) }",
                        "func main() { let x = 64; print(67 >> x) }",
                        "func main() { print(i64(9223372036854775808.0)) }"}) {
        for (unsigned optimization : {0u, 2u}) {
            auto result = native(source, optimization, options);
            CHECK(result.exit_code == 101);
            CHECK(result.err.find("runtime error[R0001]") != std::string::npos);
        }
    }
}
TEST_CASE("LLVM implements exactly once cleanup at every optimization level",
          "[native][ownership]") {
    for (unsigned optimization : {0u, 2u}) {
        auto result = native(R"(
struct Resource { let id: Int; deinit { print(self.id) } }
struct Pair { let first: Resource; let second: Resource; deinit { print(67) } }
func take(_ value: Resource) { print(value.id + 100) }
func main() {
    var first = Resource(id: 1)
    first = Resource(id: 2)
    take(consume first)
    for i in 3...5 {
        let local = Resource(id: i)
        if i == 4 { continue }
        if i == 5 { break }
    }
    let pair = Pair(first: Resource(id: 6), second: Resource(id: 7))
    let array = [Resource(id: 8), Resource(id: 9)]
}

)",
                             optimization);
        INFO(result.err);
        REQUIRE(result.exit_code == 0);
        CHECK(result.out == "1\n102\n2\n3\n4\n5\n9\n8\n67\n7\n6\n");
    }
}
TEST_CASE("replacing an inout parameter or self destroys the old value", "[native][ownership]") {
    for (unsigned optimization : {0u, 2u}) {
        auto result = native(R"(
struct Kapija { var id: Int; deinit { print(self.id) } }
enum Vrata { case otvorena(Kapija), zatvorena }
func zameni(_ k: inout Kapija) { k = Kapija(id: 2) }
func zatvori(_ v: inout Vrata) { v = .zatvorena }
struct Kula {
    var k: Kapija
    mutating func obnovi() { self = Kula(k: Kapija(id: self.k.id + 10)) }
}
func main() {
    var k = Kapija(id: 1)
    zameni(&k)
    print(-1)
    var v = Vrata.otvorena(Kapija(id: 3))
    zatvori(&v)
    print(-2)
    var kula = Kula(k: Kapija(id: 4))
    kula.obnovi()
    print(-3)
}
)",
                             optimization);
        INFO(result.err);
        REQUIRE(result.exit_code == 0);
        CHECK(result.out == "1\n-1\n3\n-2\n4\n-3\n14\n2\n");
    }
}
TEST_CASE("LLVM emits aligned enum payloads and cleanup during propagation", "[native][variants]") {
    for (unsigned optimization : {0u, 2u}) {
        auto result = native(R"(
struct Resource { let id: Int; deinit { print(self.id) } }
enum Value { case empty; case tiny(i8); case pair(Int, Int); case real(f64) }
func sum(_ value: Value) -> Int {
    switch value {
    case .empty: return 0
    case .tiny(let byte): return Int(byte)
    case .pair(let a, let b): return a + b
    case .real(let value): return Int(value)
    }
}
func fail() -> Result<Int, Int> { return .err(67) }
func propagate() -> Result<Int, Int> {
    let resource = Resource(id: 1)
    let value = fail()?
    return .ok(value)
}
func main() {
    print(sum(Value.tiny(-67)))
    print(sum(Value.pair(60, 7)))
    print(sum(Value.real(67.0)))
    switch propagate() {
    case .ok(let value): print(-1)
    case .err(let value): print(value)
    }
    let optional: Int? = .some(67)
    switch optional {
    case .none: print(0)
    case .some(let value): print(value)
    }
}
)",
                             optimization);
        INFO(result.err);
        REQUIRE(result.exit_code == 0);
        CHECK(result.out == "-67\n67\n67\n1\n67\n67\n");
    }
}
TEST_CASE("native views retain behavior with checking enabled or disabled", "[native][borrowing]") {
    const std::string source = R"(
func view(_ x: inout Int) -> MutRef<Int> from x { return inout x }
func read(_ x: borrowing Int) -> Ref<Int> from x { return borrow x }
func main() -> Int {
    var x = 60
    let writable = view(&x)
    writable.pointee += 7
    let shared = read(x)
    print(shared.pointee)
    x += 1
    return x - 1
}
)";
    for (bool checked : {true, false}) {
        CompileOptions options;
        options.borrow_check = checked;
        for (unsigned optimization : {0u, 2u}) {
            auto result = native(source, optimization, options);
            INFO(result.err);
            CHECK(result.exit_code == 67);
            CHECK(result.out == "67\n");
        }
    }
}
#endif
TEST_CASE("driver errors are structured and embedding does not exit", "[driver][diagnostics]") {
    std::ostringstream out, err;
    std::vector<std::string> args{"--diagnostics=json", "--not-an-option"};
    CHECK(run_driver(args, out, err) == 1);
    CHECK(out.str().empty());
    CHECK(err.str().find("\"E0001\"") != std::string::npos);
    out.str("");
    err.str("");
    args = {"--help"};
    CHECK(run_driver(args, out, err) == 0);
    CHECK(out.str().find("--borrow-check") != std::string::npos);
}
#ifdef YUGO_HAS_LLVM
TEST_CASE("generic resources and static protocol dispatch execute at O0 and O2",
          "[native][generics]") {
    for (unsigned optimization : {0u, 2u}) {
        for (bool borrow_check : {true, false}) {
            CompileOptions options;
            options.borrow_check = borrow_check;
            auto result = native(R"(
protocol Value { func get() -> Int }
struct Number: Value {
    let value: Int
    func get() -> Int { return self.value }
    deinit { print(self.value) }
}
struct Holder<T: Value> {
    let item: T
    func get() -> Int { return self.item.get() }
    deinit { print(20) }
}
func transfer<T>(_ value: T) -> T { return consume value }
func main() -> Int {
    let number = Number(value: 67)
    let holder = Holder<Number>(item: transfer<Number>(consume number))
    return holder.get()
}
)",
                                 optimization, options);
            INFO(result.err);
            CHECK(result.exit_code == 67);
            CHECK(result.out == "20\n67\n");
        }
    }
}
#endif
