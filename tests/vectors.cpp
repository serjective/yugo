#include "concurrency_support.h"
#include <bit>
#include <sstream>

using namespace yugo;
using concurrency_test::compile;
using concurrency_test::execute;

namespace {
struct Lane {
    const char* name;
    uint64_t bytes;
};
const Lane lane_types[] = {{"Bool", 1}, {"i8", 1},   {"u8", 1},  {"i16", 2},  {"u16", 2},
                           {"f16", 2},  {"bf16", 2}, {"i32", 4}, {"u32", 4},  {"f32", 4},
                           {"i64", 8},  {"u64", 8},  {"Int", 8}, {"UInt", 8}, {"f64", 8}};
std::unique_ptr<Compilation> compile_with_simd(const std::string& simd, const std::string& source) {
    CompileOptions options;
    options.load_module = [simd](std::string_view name) -> ModuleLoadResult {
        if (name == "simd") {
            return {{{"simd.yugo", simd}}, ""};
        }
        return collection_test::library(name);
    };
    return compile_for_host({{"balkan-vectors.yugo", source}}, options);
}
const Diagnostic* find(const Compilation& compilation, std::string_view code) {
    for (const auto& diagnostic : compilation.diagnostics.all()) {
        if (diagnostic.code == code) {
            return &diagnostic;
        }
    }
    return nullptr;
}
#ifdef YUGO_HAS_LLVM
ProcessResult native_with_misaligned(Compilation& compilation, unsigned optimization) {
    TempDirectory directory;
    auto helper = directory.path() / "misaligned.c";
    auto helper_object = directory.path() / "misaligned.o";
    auto object = directory.path() / "balkan.o";
    auto binary = directory.path() / "balkan";
    std::string error;
    REQUIRE(write_file(helper,
                       "#include <stdint.h>\nint64_t balkan_misaligned(const void* p, int64_t a) "
                       "{ return (int64_t)((uintptr_t)p % (uintptr_t)a); }\n",
                       error));
    auto compiled =
        run_process({"/usr/bin/cc", "-c", helper.string(), "-o", helper_object.string()}, 120);
    INFO(compiled.err);
    REQUIRE(compiled.ok());
    auto emitted = emit_llvm(compilation.module, compilation.sources, compilation.diagnostics,
                             {OutputKind::Object, optimization, true});
    INFO(compilation.diagnostics.render_text(compilation.sources));
    REQUIRE(emitted.success);
    REQUIRE(write_file(object, emitted.bytes, error));
    auto linked = run_process({"/usr/bin/cc", object.string(), helper_object.string(),
                               YUGO_TEST_RUNTIME, "-o", binary.string()},
                              120);
    INFO(linked.err);
    REQUIRE(linked.ok());
    return run_process({binary.string()}, 120);
}
#endif
}

TEST_CASE("repeated SIMD lanes lower to splats without a pattern fill", "[vector][bulga]") {
    const std::string source = R"(
unsafe module
import raw
import simd
typealias Vardar = simd.Vector<i32, 4>
@inline(.always)
func izmir(_ v: i32) -> Vardar { return [v; 4] }
@inline(.never)
func mostar(_ p: *mut Vardar, _ n: Int, _ v: i32) {
    for i in 0..<n {
        var a = izmir(v)
        let dst = raw.offset(p, by: i)
        let b = raw.read_unaligned(raw.as_const(dst))
        for k in 0..<4 { a.lanes[k] = a.lanes[k] &+ b.lanes[k] &* 3 }
        raw.write_unaligned(dst, value: a)
    }
}
func main() -> Int {
    let edirne: simd.Vector<Bool, 3> = [true; 3]
    let skopje: simd.Vector<i16, 8> = [1; 8]
    assert(edirne.lanes[2])
    var nis: [Vardar; 8] = [[i32(1); 4]; 8]
    mostar(&nis[0], 8, 63)
    return Int(nis[3].lanes[2]) + Int(skopje.lanes[7])
}
)";
    execute(source);
#ifdef YUGO_HAS_LLVM
    auto c = compile(source);
    REQUIRE(c->ok());
    auto ir = concurrency_test::llvm_ir(*c, 2);
    auto body = concurrency_test::llvm_function_body(ir, "@yugo_Main_mostar_");
    CHECK(body.find("store <") != std::string::npos);
    CHECK(body.find("memset") == std::string::npos);
#endif
}

TEST_CASE("dependent rounds of widening lane loops stay vectorized before inlining",
          "[vector][bulga][lane-loops]") {
    // Three rounds are enough for the unrolled scalar expressions to exceed
    // SLP's search depth. Compare every lane with an independent scalar loop.
    const std::string source = R"(
unsafe module
import raw
import simd
typealias Drina = simd.Vector<i16, 8>
@inline(.always)
func izmir(_ t: *mut Drina, _ a: Int, _ b: Int, _ c: i32, _ s: i32) {
    let p = raw.read_unaligned(raw.as_const(raw.offset(t, by: a)))
    let q = raw.read_unaligned(raw.as_const(raw.offset(t, by: b)))
    var x = p
    var y = q
    for i in 0..<8 {
        let u = i32(p.lanes[i]) &* c &- i32(q.lanes[i]) &* s
        x.lanes[i] = i16(truncating: (u &+ 2048) >> 12)
    }
    for i in 0..<8 {
        let v = i32(p.lanes[i]) &* s &+ i32(q.lanes[i]) &* c
        y.lanes[i] = i16(truncating: (v &+ 2048) >> 12)
    }
    raw.write_unaligned(raw.offset(t, by: a), value: x)
    raw.write_unaligned(raw.offset(t, by: b), value: y)
}
@inline(.never)
func mostar(_ out: *mut Drina) {
    var skopje: [Drina; 8] = [[i16(0); 8]; 8]
    let t: *mut Drina = &skopje[0]
    const for i in 0..<8 {
        skopje[i] = raw.read_unaligned(raw.as_const(raw.offset(out, by: i)))
    }
    const for k in 0..<3 {
        const for i in 0..<4 {
            izmir(t, i, 7 - (i ^ k), i32(4000 - 60*i - k), i32(800 + 100*i + k))
        }
    }
    const for i in 0..<8 {
        raw.write_unaligned(raw.offset(out, by: i), value: skopje[i])
    }
}
func main() -> Int {
    let nis: Drina = [-32768, -32767, -2048, -1, 0, 67, 2048, 32767]
    var vardar: [Drina; 8] = [nis; 8]
    for i in 0..<8 { vardar[i] = nis &+ [i16(i); 8] }
    mostar(&vardar[0])
    for lane in 0..<8 {
        var ohrid = [i16(0); 8]
        for i in 0..<8 { ohrid[i] = nis.lanes[lane] &+ i16(i) }
        for k in 0..<3 {
            for i in 0..<4 {
                let j = 7 - (i ^ k)
                let c = i32(4000 - 60*i - k)
                let s = i32(800 + 100*i + k)
                let p = i32(ohrid[i])
                let q = i32(ohrid[j])
                ohrid[i] = i16(truncating: (p*c - q*s + 2048) >> 12)
                ohrid[j] = i16(truncating: (p*s + q*c + 2048) >> 12)
            }
        }
        for i in 0..<8 { assert(vardar[i].lanes[lane] == ohrid[i]) }
    }
    return 67
}
)";
    execute(source);
#ifdef YUGO_HAS_LLVM
    for (const auto* target : {"arm64-macos", "x86_64-macos", "x86-linux"}) {
        CAPTURE(target);
        CompileOptions options;
        options.target.triple = target;
        options.load_module = collection_test::library;
        options.profile = Profile::Release;
        auto c = yugo::compile({{"ohrid.yugo", source}}, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto ir = concurrency_test::llvm_ir(*c, 2);
        auto body = concurrency_test::llvm_function_body(ir, "@yugo_Main_mostar_");
        CHECK(body.find("sext <8 x i16>") != std::string::npos);
        CHECK(body.find("trunc <8 x i32>") != std::string::npos);
        CHECK(body.find("extractelement") == std::string::npos);
        CHECK(body.find("@yugo_Main_izmir_") == std::string::npos);
        std::istringstream lines(body);
        unsigned products = 0;
        for (std::string line; std::getline(lines, line);) {
            if (line.find(" = mul ") != std::string::npos) {
                INFO(line);
                CHECK(line.find("<8 x i32>") != std::string::npos);
                ++products;
            }
        }
        CHECK(products > 0);
    }
#endif
}

TEST_CASE("lane loops preserve dependencies and scalar traps", "[vector][lane-loops]") {
    execute(R"(
import simd
func main() -> Int {
    var skopje: simd.Vector<i32, 8> = [0, 0, 0, 0, 0, 0, 0, 59]
    for i in 0..<8 { skopje.lanes[i] = skopje.lanes[(i + 7) % 8] &+ 1 }
    return Int(skopje.lanes[7])
}
)");
    concurrency_test::traps(R"(
import simd
func main() -> Int {
    var nis: simd.Vector<i16, 8> = [0, 1, 2, 3, 4, 5, 6, 32767]
    for i in 0..<8 { nis.lanes[i] = nis.lanes[i] + 1 }
    return Int(nis.lanes[0])
}
)",
                            "integer overflow");
    concurrency_test::traps(R"(
import simd
func main() -> Int {
    var izmir: simd.Vector<i32, 8> = [1, 2, 3, 4, 5, 6, 7, 32]
    for i in 0..<8 { izmir.lanes[i] = i32(67) >> izmir.lanes[i] }
    return Int(izmir.lanes[0])
}
)",
                            "invalid shift count");
}

TEST_CASE("vectors have the layout of hardware vectors", "[vector]") {
    std::ostringstream source, expected;
    source << "import raw\nimport simd\nstruct Konak<V> {\n    let tag: u8\n    let v: V\n}\n"
              "func show<V>() {\n    print(raw.size_of<V>() * 1000 + raw.alignment_of<V>())\n"
              "    print(raw.stride_of<V>() * 1000000 + raw.size_of<[V; 3]>() * 1000 + "
              "raw.size_of<Konak<V>>())\n}\nfunc main() -> Int {\n";
    for (const auto& lane : lane_types) {
        for (uint64_t n = 2; n <= 16 && std::bit_ceil(n) * lane.bytes <= 64; ++n) {
            auto size = std::bit_ceil(n) * lane.bytes;
            source << "    show<simd.Vector<" << lane.name << ", " << n << ">>()\n";
            expected << size * 1000 + size << "\n"
                     << size * 1000000 + 3 * size * 1000 + 2 * size << "\n";
        }
    }
    source << "    return 67\n}\n";
    execute(source.str(), {67, expected.str()});
}

TEST_CASE("vector lanes are array places everywhere", "[vector]") {
    execute(R"(import simd
struct Pazar {
    var stalls: [simd.Vector<u8, 3>; 2]
    let open: simd.Vector<Bool, 3>
}
const ohrid = simd.Vector<i32, 4>(lanes: [1, 2, 3, 67])
const func kotor(_ v: simd.Vector<i32, 4>) -> i32 {
    var w = v
    w.lanes[0] = w.lanes[3] - w.lanes[1]
    return w.lanes[0]
}
const budva = kotor(ohrid)
func widen(_ v: inout simd.Vector<f16, 3>) {
    v.lanes[1] = v.lanes[0] + v.lanes[2]
}
func swap(_ v: simd.Vector<f64, 2>) -> simd.Vector<f64, 2> {
    return simd.Vector<f64, 2>(lanes: [v.lanes[1], v.lanes[0]])
}
func main() -> Int {
    var h = simd.Vector<f16, 3>(lanes: [0.5, 1.5, 2.5])
    widen(&h)
    var pazar = Pazar(stalls: [simd.Vector<u8, 3>(lanes: [1, 2, 3]); 2],
                      open: simd.Vector<Bool, 3>(lanes: [true, false, true]))
    pazar.stalls[1].lanes[2] = 67
    let d = swap(simd.Vector<f64, 2>(lanes: [0.25, 6.5]))
    var wide = simd.Vector<i8, 16>(lanes: [0; 16])
    for i in 0..<16 { wide.lanes[i] = i8(i) - 8 }
    print(ohrid.lanes[3])
    print(budva)
    print(h.lanes[1])
    print(pazar.stalls[0].lanes[2] + pazar.stalls[1].lanes[2])
    print(pazar.open.lanes[1] || pazar.open.lanes[2])
    print(d.lanes[0] - d.lanes[1])
    print(wide.lanes[0] + wide.lanes[15])
    let i = Int(budva) - 62
    return Int(ohrid.lanes[i])
}
)",
            {67, "67\n65\n3.0\n70\ntrue\n6.25\n-1\n"});
    concurrency_test::traps(R"(import simd
func main() -> Int {
    let v = simd.Vector<f32, 3>(lanes: [1.0, 2.0, 3.0])
    var i = 2
    i += 1
    return Int(v.lanes[i])
}
)",
                            "index out of bounds");
}

TEST_CASE("vectors keep 32- and 64-byte alignment in every storage", "[vector]") {
    const std::string source = R"(import core
import raw
import simd
import task
@extern("C") unsafe func balkan_misaligned(_ p: *u8, _ alignment: Int) -> Int
typealias Wide = simd.Vector<f64, 8>
typealias Half = simd.Vector<f32, 8>
enum Bosna { case none; case wide(Wide); case half(Half, u8) }
struct Konak { let tag: u8; var v: Wide }
func checkMut<T>(_ p: *mut T) -> Int { return check<T>(raw.as_const<T>(p)) }
func check<T>(_ p: *T) -> Int {
    CHECK_BODY
}
func make(_ x: f64) -> Wide {
    return Wide(lanes: [x, x + 1.0, x + 2.0, x + 3.0, x + 4.0, x + 5.0, x + 6.0, x + 7.0])
}
func total(_ v: borrowing Wide) -> f64 {
    var s = 0.0
    for i in 0..<8 { s = s + v.lanes[i] }
    return s
}
async func izmir(_ x: f64) -> f64 {
    let v = make(x)
    var bad = 0
    unsafe { bad = check<Wide>(&v) }
    await task.yield_now()
    return total(v) + f64(bad) * 1000.0
}
func main() -> Int {
    var bad = 0
    let a = make(1.0)
    let o: Wide? = .some(make(2.0))
    let e = Bosna.wide(make(3.0))
    let h = Bosna.half(Half(lanes: [1.0; 8]), 7)
    var k = Konak(tag: 1, v: make(4.0))
    k.v.lanes[7] = 67.0
    let u = core.unique<Wide>(make(5.0))
    let s = core.shared<Wide>(make(6.0))
    var b: core.Buffer<Wide> = [make(7.0), make(8.0), make(9.0)]
    let arena = core.arena(capacity: 4096)
    let allocator = core.arena_allocator(arena)
    var arenaSum = 0.0
    switch core.try_unique<Wide>(make(10.0), allocator: allocator) {
    case .ok(let owner):
        unsafe { bad += check<Wide>(&owner.pointee) }
        arenaSum = total(owner.pointee)
    case .err(_): return 1
    }
    unsafe {
        bad += check<Wide>(&a)
        bad += checkMut<Konak>(&k)
        bad += checkMut<Wide>(&k.v)
        bad += check<Wide>(&u.pointee)
        bad += check<Wide>(&s.pointee)
        bad += checkMut<Wide>(&b[1])
        bad += checkMut<Wide>(&b[2])
    }
    switch o { case .some(let w): print(total(w)) case .none: return 2 }
    switch e { case .wide(let w): print(total(w)) default: return 3 }
    switch h { case .half(let w, let t): print(w.lanes[7] + f32(t)) default: return 4 }
    print(total(k.v))
    print(total(u.pointee) + total(s.pointee) + total(b[2]) + arenaSum)
    print(task.block_on(izmir(11.0)))
    print(bad)
    return 67
}
)";
    const std::string output = "44.0\n52.0\n8.0\n116.0\n352.0\n116.0\n0\n";
    auto with = [&](const std::string& body) {
        auto text = source;
        text.replace(text.find("CHECK_BODY"), 10, body);
        return text;
    };
    execute(with("let _ = p\n    return 0"), {67, output});
#ifdef YUGO_HAS_LLVM
    for (auto profile : {Profile::Debug, Profile::Release}) {
        auto compilation =
            compile(with("unsafe { return balkan_misaligned(raw.cast_const<T, u8>(p), "
                         "raw.alignment_of<T>()) }"),
                    true, profile);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        for (unsigned optimization : {0u, 2u}) {
            auto run = native_with_misaligned(*compilation, optimization);
            INFO(run.err);
            CHECK(run.exit_code == 67);
            CHECK(run.out == output);
        }
    }
#endif
}

TEST_CASE("vector types outside the lane limits are E0250", "[vector][diagnostics]") {
    struct Case {
        std::string declaration, body, written, message;
    };
    std::vector<Case> cases{
        {"", "let a: simd.Vector<f32, 17>? = nil\n    let _ = a", "simd.Vector<f32, 17>?",
         "simd.Vector holds 2 to 16 lanes; 'simd.Vector<f32, 17>' has 17"},
        {"struct Ohrid { let v: simd.Vector<u8, 1> }", "let _: Ohrid? = nil", "simd.Vector<u8, 1>",
         "simd.Vector holds 2 to 16 lanes; 'simd.Vector<u8, 1>' has 1"},
        {"", "let b = simd.Vector<f64, 9>(lanes: [1.0; 9])\n    let _ = b",
         "let b = simd.Vector<f64, 9>(lanes: [1.0; 9])",
         "simd.Vector holds at most 64 bytes; 'simd.Vector<f64, 9>' needs 128"},
        {"struct Konak<T: core.VectorElement> { let v: simd.Vector<T, 16> }",
         "let c: Konak<i64>? = nil\n    let _ = c", "let c: Konak<i64>? = nil",
         "simd.Vector holds at most 64 bytes; 'simd.Vector<i64, 16>' needs 128"},
    };
    for (const auto& ohrid : cases) {
        auto c = compile("import core\nimport simd\n" + ohrid.declaration +
                         "\nfunc main() {\n    " + ohrid.body + "\n}\n");
        INFO(c->diagnostics.render_text(c->sources));
        auto diagnostic = find(*c, "E0250");
        REQUIRE(diagnostic);
        CHECK(diagnostic->message == ohrid.message);
        CHECK(c->sources.text(diagnostic->span) == ohrid.written);
    }
    auto c = compile(R"(import core
import simd
func kotor<T: core.VectorElement, const N: Int>(_ x: T) -> Int {
    let v = simd.Vector<T, N>(lanes: [x; N])
    let _ = v
    return N
}
func ohrid<const N: Int>() -> Int { return kotor<u8, N>(3) }
func main() -> Int { return ohrid<1>() + ohrid<4>() }
)");
    INFO(c->diagnostics.render_text(c->sources));
    auto diagnostic = find(*c, "E0250");
    REQUIRE(diagnostic);
    CHECK(diagnostic->message == "simd.Vector holds 2 to 16 lanes; 'simd.Vector<u8, 1>' has 1");
    CHECK(c->sources.text(diagnostic->span) == "let v = simd.Vector<T, N>(lanes: [x; N])");
    REQUIRE(diagnostic->labels.size() == 2);
    CHECK(c->sources.text(diagnostic->labels[0].span) == "kotor<u8, N>(3)");
    CHECK(c->sources.text(diagnostic->labels[1].span) == "ohrid<1>()");
    CHECK(diagnostic->labels[1].message == "requested by this instantiation");
    REQUIRE(diagnostic->notes.size() == 1);
    CHECK(diagnostic->notes[0] == "use 2 to 16 lanes of at most 64 bytes in all");
}

TEST_CASE("only the simd module declares vectors and lane types", "[vector][diagnostics]") {
    auto c = compile(R"(import core
@simd
struct Ohrid<T: core.VectorElement, const N: Int> { var lanes: [T; N] }
struct Izmir {}
extension Izmir: core.Real {}
extension Izmir: core.VectorElement {}
func main() {}
)");
    INFO(c->diagnostics.render_text(c->sources));
    auto reserved = find(*c, "E0102");
    REQUIRE(reserved);
    CHECK(reserved->message == "@simd is reserved for the simd module");
    CHECK(c->sources.text(reserved->span) == "simd");
    std::vector<std::string> closed;
    for (const auto& diagnostic : c->diagnostics.all()) {
        if (diagnostic.code == "E0227") {
            closed.push_back(diagnostic.message);
            CHECK(diagnostic.notes.size() == 1);
        }
    }
    CHECK(closed ==
          std::vector<std::string>{"only built-in types conform to 'core.Real'",
                                   "only built-in types conform to 'core.VectorElement'"});
    auto arguments = compile_with_simd(
        "import core\n@simd(4)\npublic struct Vector<T: core.VectorElement, const N: Int> {\n    "
        "public var lanes: [T; N]\n}\n",
        "import simd\nfunc main() { let _: simd.Vector<f32, 4>? = nil }\n");
    INFO(arguments->diagnostics.render_text(arguments->sources));
    auto attribute = find(*arguments, "E0102");
    REQUIRE(attribute);
    CHECK(attribute->message == "@simd takes no arguments");
}

TEST_CASE("a simd module differing from the compiler's contract is E0901",
          "[vector][diagnostics]") {
    std::vector<std::string> declarations{
        "public struct Vector<T: core.VectorElement, const N: Int> {\n    public let lanes: [T; "
        "N]\n}",
        "public struct Vector<T: core.VectorElement, const N: Int> {\n    public var lanes: [T; "
        "4]\n}",
        "public struct Vector<T: core.VectorElement, const N: Int> {\n    public var lanes: [T; "
        "N]\n    public var tag: u8\n}",
        "public struct Vector<T: core.Numeric, const N: Int> {\n    public var lanes: [T; N]\n}",
        "public struct Vector<T: core.VectorElement, const N: Int> {\n    public var lanes: [T; "
        "N]\n    deinit {}\n}",
        "public struct Vector<T: core.VectorElement, U: core.VectorElement, const N: Int> {\n    "
        "public var lanes: [T; N]\n}",
    };
    for (const auto& declaration : declarations) {
        INFO(declaration);
        auto c = compile_with_simd("import core\n@simd\n" + declaration + "\n",
                                   "import simd\nfunc main() {}\n");
        INFO(c->diagnostics.render_text(c->sources));
        auto diagnostic = find(*c, "E0901");
        REQUIRE(diagnostic);
        CHECK(diagnostic->message.starts_with(
            "simd.Vector differs from the compiler's contract: `@simd struct Vector<T: "
            "core.VectorElement, const N: Int> { var lanes: [T; N] }`"));
        CHECK(c->sources.text(diagnostic->span).starts_with("struct Vector<"));
    }
}

TEST_CASE("vector literals build vectors where a vector is expected", "[vector]") {
    execute(R"(import core
import simd
typealias Rgba = simd.Vector<f32, 4>
struct Boya {
    var color: Rgba
    let mask: simd.Vector<Bool, 2>
}
const ohrid: simd.Vector<i32, 4> = [1, 2, 3, 67]
const lake = ohrid[3]
const kotor: simd.Vector<i32, 3> = [7; 3]
func splat<T: core.VectorElement, const N: Int>(_ x: T) -> simd.Vector<T, N> {
    return [x; N]
}
func sum(_ v: simd.Vector<u16, 3>) -> u16 { return v[0] + v[1] + v[2] }
func paint() -> Rgba { return [0.25, 0.5, 0.75, 1.0] }
func main() -> Int {
    let a: Rgba = [1, 2, 3, 4]
    var b = Boya(color: [0.5; 4], mask: [true, false])
    b.color = paint()
    let grid: [simd.Vector<i8, 2>; 2] = [[1, -2], [3, -4]]
    let s: simd.Vector<f64, 3> = splat<f64, 3>(2.5)
    print(a[3])
    print(b.color[1] + b.color[3])
    print(b.mask[0] && !b.mask[1])
    print(grid[1][0] + grid[0][1])
    print(sum([60, 5, 2]))
    print(s[2])
    print(lake + kotor[2])
    return Int(ohrid[3])
}
)",
            {67, "4.0\n1.5\ntrue\n1\n67\n2.5\n74\n"});
}

TEST_CASE("indexes and swizzles read and write lanes", "[vector]") {
    execute(R"(import simd
typealias Vec3 = simd.Vector<f32, 3>
func mirror(_ v: inout Vec3) {
    v.xz = v.zx
}
func make(_ x: f32) -> simd.Vector<f32, 4> { return [x, x + 1.0, x + 2.0, x + 3.0] }
const func swap(_ v: simd.Vector<i32, 2>) -> simd.Vector<i32, 2> {
    var w = v
    w.x = v.y
    w.y = v.x
    return w.yx.yx
}
const ankara = swap([60, 7])
const bursa: simd.Vector<i32, 4> = [1, 2, 3, 4]
const izmit = bursa.wzyx
const sinop = bursa.w + izmit[3] + izmit.g
func main() -> Int {
    var v: Vec3 = [1, 2, 3]
    mirror(&v)
    v.y = 67
    var c: simd.Vector<u8, 4> = [10, 20, 30, 40]
    c.rg = c.gr
    c.bga = [1, 2, 3]
    let w = make(1.0).wzy
    let i = 2
    c[i] = c[i] + 5
    c.a += 1
    print(v.x * 10.0 + v.z)
    print(Int(c[0]) * 1000000 + Int(c[1]) * 10000 + Int(c[2]) * 100 + Int(c.a))
    print(w.x * 100.0 + w.y * 10.0 + w.z)
    print(ankara[0])
    print(izmit.x)
    print(sinop)
    return Int(v.y)
}
)",
            {67, "31.0\n20020604\n432.0\n7\n4\n8\n"});
}

TEST_CASE("vector literals, lanes and swizzles report precise errors", "[vector][diagnostics]") {
    struct Case {
        std::string body, code, message, span;
    };
    std::vector<Case> cases{
        {"let v: simd.Vector<f32, 4> = [1.0, 2.0, 3.0]", "E0203",
         "'simd.Vector<f32, 4>' has 4 lanes; this literal has 3", "[1.0, 2.0, 3.0]"},
        {"let v: simd.Vector<f32, 4> = [1.0; 3]", "E0203",
         "'simd.Vector<f32, 4>' has 4 lanes; this literal has 3", "[1.0; 3]"},
        {"let v: simd.Vector<f32, 2> = [1, 2]\n    let _ = v.z", "E0201",
         "'simd.Vector<f32, 2>' has no lane 'z'", "v.z"},
        {"let v: simd.Vector<f32, 2> = [1, 2]\n    let _ = v.xg", "E0201",
         "swizzle 'xg' mixes the lane names x y z w and r g b a", "v.xg"},
        {"let v: simd.Vector<f32, 8> = [0; 8]\n    let _ = v.x", "E0201",
         "swizzles name lanes of vectors with at most 4 lanes; 'simd.Vector<f32, 8>' has 8", "v.x"},
        {"let v: simd.Vector<f32, 2> = [1, 2]\n    let _ = v.q", "E0201",
         "'simd.Vector<f32, 2>' has no field 'q'", "v.q"},
        {"var v: simd.Vector<f32, 2> = [1, 2]\n    v.xx = [3, 4]", "E0206",
         "swizzle 'xx' names a lane twice; an assignment writes each lane once", "v.xx"},
        {"let v: simd.Vector<f32, 2> = [1, 2]\n    v.x = 3", "E0206",
         "assignment requires mutable storage", "v.x"},
        {"let v: simd.Vector<f32, 2> = [1, 2]\n    v[0] = 3", "E0206",
         "assignment requires mutable storage", "v[0]"},
        {"let v: simd.Vector<f32, 2> = [1, 2]\n    v.yx = v", "E0206",
         "assignment requires mutable storage", "v.yx"},
    };
    for (const auto& kotor : cases) {
        auto c = compile("import simd\nfunc main() {\n    " + kotor.body + "\n}\n");
        INFO(c->diagnostics.render_text(c->sources));
        auto diagnostic = find(*c, kotor.code);
        REQUIRE(diagnostic);
        CHECK(diagnostic->message == kotor.message);
        CHECK(c->sources.text(diagnostic->span) == kotor.span);
    }
    auto generic = compile(R"(import simd
func budva<const N: Int>() -> simd.Vector<f32, N> { return [1.0, 2.0] }
func bar<const N: Int>(_ v: simd.Vector<f32, N>) -> f32 { return v.x }
func main() {}
)");
    INFO(generic->diagnostics.render_text(generic->sources));
    std::vector<std::string> messages;
    for (const auto& diagnostic : generic->diagnostics.all()) {
        messages.push_back(diagnostic.message);
    }
    REQUIRE(messages.size() == 2);
    CHECK(messages[0] == "'simd.Vector<f32, N>' has N lanes; this literal has 2");
    CHECK(generic->diagnostics.all()[0].notes ==
          std::vector<std::string>{
              "a list fits only a known lane count; repeat a value with [x; N] and set lanes "
              "by index"});
    CHECK(messages[1] ==
          "swizzles name lanes of vectors with at most 4 lanes; 'simd.Vector<f32, N>' has N");
    auto folded = compile("import simd\nconst ohrid: simd.Vector<i32, 2> = [1, 2]\nconst kotor "
                          "= ohrid[2]\nfunc main() {}\n");
    auto bounds = find(*folded, "E0350");
    REQUIRE(bounds);
    CHECK(folded->sources.text(bounds->span) == "ohrid[2]");
}

TEST_CASE("lane-wise operators follow each lane's scalar rules", "[vector]") {
    execute(R"(import simd
typealias Vec4 = simd.Vector<f32, 4>
typealias Ints = simd.Vector<i32, 4>
typealias Mask = simd.Vector<Bool, 4>
const doubled: Ints = [1, 2, 3, 4] * 2
const same = doubled == [2, 4, 6, 8]
const negated: Ints = -doubled
const both: Mask = [true, false, true, true] & [true, true, false, true]
const func dot(_ a: Ints, _ b: Ints) -> i32 {
    let p = a * b
    return p[0] + p[1] + p[2] + p[3]
}
const dotted = dot(doubled, [1; 4])
func show(_ v: Vec4) {
    print(v[0])
    print(v[1])
    print(v[2])
    print(v[3])
}
func total(_ v: Ints) -> i32 { return v[0] + v[1] + v[2] + v[3] }
func bits(_ m: Mask) -> Int {
    var result = 0
    for k in 0..<4 {
        if m[k] { result += 1 << k }
    }
    return result
}
func scale(_ v: Vec4, _ s: f32) -> Vec4 { return v * s + s * v - v / s }
func main() -> Int {
    let a: Vec4 = [1, 2, 3, 4]
    let b: Vec4 = [0.5, 0.25, 2, -1]
    show(a + b * a - -b)
    show(scale(a, 2))
    let i: Ints = [7, -8, 9, 67]
    let j: Ints = [2, 3, -4, 1]
    print(total(i / j))
    print(total(i % j))
    print(total(i & j))
    print(total(i | j))
    print(total(i ^ j))
    print(total(i << [1, 2, 3, 0]))
    print(total(~i))
    print(total(-i))
    let big: simd.Vector<u8, 2> = [250, 10]
    let wrapped = big &+ [10, 10]
    print(Int(wrapped[0]) * 100 + Int(wrapped[1]))
    let m: Mask = [true, false, true, false]
    let n: Mask = [true, true, false, false]
    print(bits(m & n) * 1000000 + bits(m | n) * 10000 + bits(m ^ n) * 100 + bits(!m))
    let zero: f32 = 0.0
    let nan = zero / zero
    let w: Vec4 = [nan, 1, 2, 3]
    let signed: Vec4 = [-0.0, 1, 2, 3]
    print(a == a && a != b && w != w && !(w == w) && signed == [0, 1, 2, 3])
    var d = a
    d += b
    d *= 2
    d /= 4
    d.xy -= [1, 1]
    d.w *= 2
    show(d)
    var e = i
    e %= j
    print(total(e))
    print(same)
    print(total(negated) + dotted)
    print(bits(both))
    return 67
}
)",
            {67, "2.0\n2.75\n11.0\n-1.0\n3.5\n7.0\n10.5\n14.0\n66\n0\n11\n66\n55\n121\n-79\n-75\n"
                 "420\n1070610\ntrue\n-0.25\n0.125\n2.5\n3.0\n0\ntrue\n0\n9\n"});
    concurrency_test::traps(R"(import simd
func main() -> Int {
    let x: simd.Vector<i8, 2> = [100, 1]
    let y = x + x
    return Int(y[1])
}
)",
                            "integer overflow");
    concurrency_test::traps(R"(import simd
func main() -> Int {
    let x: simd.Vector<i32, 3> = [1, 2, 3]
    var y: simd.Vector<i32, 3> = [1, 1, 1]
    y.z -= 1
    return Int((x / y)[0])
}
)",
                            "division by zero");
}

TEST_CASE("one-instruction lane operations agree with each lane's scalar rules", "[vector]") {
    execute(R"(import core
import simd
func agree<T: core.Numeric, const N: Int>(_ a: simd.Vector<T, N>, _ b: simd.Vector<T, N>) -> Bool {
    for i in 0..<N {
        if a.lanes[i] != b.lanes[i] { return false }
    }
    return true
}
func sarajevo(_ v: simd.Vector<f64, 8>, _ w: simd.Vector<f64, 8>, _ s: f64) -> Int {
    let r = v / s * w + s * v - -w
    var e: simd.Vector<f64, 8> = [0; 8]
    for k in 0..<8 { e.lanes[k] = v.lanes[k] / s * w.lanes[k] + s * v.lanes[k] - -w.lanes[k] }
    var t = v
    t *= s
    t /= w
    t -= v
    var u: simd.Vector<f64, 8> = [0; 8]
    for k in 0..<8 { u.lanes[k] = v.lanes[k] * s / w.lanes[k] - v.lanes[k] }
    return if agree(r, e) && agree(t, u) { 0 } else { 1 }
}
func mostar(_ v: simd.Vector<f32, 3>, _ s: f32) -> Int {
    let r = -(v / s) * v
    var e: simd.Vector<f32, 3> = [0; 3]
    for k in 0..<3 { e.lanes[k] = -(v.lanes[k] / s) * v.lanes[k] }
    return if agree(r, e) { 0 } else { 2 }
}
func edirne(_ a: simd.Vector<i8, 16>, _ b: simd.Vector<i8, 16>) -> Int {
    let r = (a &+ b) ^ (a &- b) &* ~a | (b & a)
    var e: simd.Vector<i8, 16> = [0; 16]
    for k in 0..<16 {
        let x = a.lanes[k]
        let y = b.lanes[k]
        e.lanes[k] = (x &+ y) ^ (x &- y) &* ~x | (y & x)
    }
    return if agree(r, e) { 0 } else { 3 }
}
func bursa(_ a: simd.Vector<u16, 8>, _ s: u16) -> Int {
    let r = a &* [s; 8] &- a
    var e: simd.Vector<u16, 8> = [0; 8]
    for k in 0..<8 { e.lanes[k] = a.lanes[k] &* s &- a.lanes[k] }
    return if agree(r, e) { 0 } else { 4 }
}
func konya(_ a: simd.Vector<i64, 2>, _ b: simd.Vector<u64, 4>) -> Int {
    // Ordinary operators that do not overflow: lane by lane where builds check overflow.
    let r = -a * a + a - a * 3
    let q = b * 5 - b + (b & [6, 7, 60, 7])
    var e: simd.Vector<i64, 2> = [0; 2]
    for k in 0..<2 { e.lanes[k] = -a.lanes[k] * a.lanes[k] + a.lanes[k] - a.lanes[k] * 3 }
    var f: simd.Vector<u64, 4> = [0; 4]
    let mask: simd.Vector<u64, 4> = [6, 7, 60, 7]
    for k in 0..<4 { f.lanes[k] = b.lanes[k] * 5 - b.lanes[k] + (b.lanes[k] & mask.lanes[k]) }
    return if agree(r, e) && agree(q, f) { 0 } else { 5 }
}
const func trabzon(_ v: simd.Vector<i32, 4>, _ w: simd.Vector<f32, 4>) -> i32 {
    let a = v &* [3; 4] &- ~v
    let b = w / 2 * w - -w
    return a.lanes[0] + a.lanes[1] + a.lanes[2] + a.lanes[3] + i32(b.lanes[3])
}
const folded = trabzon([1, -2, 2147483647, 67], [1, 2, 3, 4])
func main() -> Int {
    for seed in 0..<12 {
        let x = f64(seed) * 0.375 - 1.25
        let v: simd.Vector<f64, 8> = [x, 1.5, -2, x * x, 0.1, -x, 7, 3.25]
        let w: simd.Vector<f64, 8> = [2, x + 4, 0.5, -3, x - 9, 1, -0.25, 6]
        var failed = sarajevo(v, w, x + 0.5) + mostar([f32(x), 2, -3], f32(seed + 1))
        let n = i8(truncating: seed * 23 - 128)
        let a: simd.Vector<i8, 16> = [n, 127, -128, 100, -100, 1, -1, 0, 67, -67, 45, n, 7, 60, 7, 99]
        let b: simd.Vector<i8, 16> = [1, 1, -1, 100, -100, n, 127, -128, 2, 3, n, -5, 6, 7, 60, 7]
        failed += edirne(a, b) + edirne(b, a)
        failed += bursa([65535, 1, 32768, 67, u16(seed), 0, 4000, 999], u16(seed * 4001))
        failed += konya([i64(seed) * 1000003, -67], [u64(seed), 67, 1 << 40, 18446744073709551615 / 8])
        if failed != 0 { return failed }
    }
    if folded != trabzon([1, -2, 2147483647, 67], [1, 2, 3, 4]) { return 6 }
    return 67
}
)");
}

TEST_CASE("vector operators report the lane rules", "[vector][diagnostics]") {
    struct Case {
        std::string body, message, note;
    };
    std::vector<Case> cases{
        {"let _ = a < b",
         "vectors have no order; 'simd.Vector<f32, 4>' compares only with '==' and '!='",
         "compare lane by lane with simd.lanes_less(a, b), a vector of Bool"},
        {"let _ = a >= b",
         "vectors have no order; 'simd.Vector<f32, 4>' compares only with '==' and '!='",
         "compare lane by lane with simd.lanes_greater_equal(a, b), a vector of Bool"},
        {"let s: f32 = 1\n    let _ = a + s",
         "lane-wise operators take two 'simd.Vector<f32, 4>' operands; found "
         "'simd.Vector<f32, 4>' and 'f32'",
         "a scalar operand works only in 'v * s', 's * v' and 'v / s'; repeat it into a vector "
         "with [s; 4] for other operators"},
        {"let s: f32 = 1\n    let _ = s / a",
         "lane-wise operators take two 'simd.Vector<f32, 4>' operands; found 'f32' and "
         "'simd.Vector<f32, 4>'",
         "a scalar operand works only in 'v * s', 's * v' and 'v / s'; repeat it into a vector "
         "with [s; 4] for other operators"},
        {"let _ = a + i",
         "lane-wise operators take two 'simd.Vector<f32, 4>' operands; found "
         "'simd.Vector<f32, 4>' and 'simd.Vector<i32, 4>'",
         ""},
        {"let _ = m + m",
         "arithmetic is not defined for Bool lanes; 'simd.Vector<Bool, 4>' has 'Bool' lanes", ""},
        {"let _ = a % b",
         "this operator requires integer lanes; 'simd.Vector<f32, 4>' has 'f32' lanes", ""},
        {"let _ = a & b",
         "this operator requires integer or Bool lanes; 'simd.Vector<f32, 4>' has 'f32' lanes", ""},
        {"let _ = -m", "'-' requires numeric lanes; 'simd.Vector<Bool, 4>' has 'Bool' lanes", ""},
        {"let _ = ~a", "'~' requires integer lanes; 'simd.Vector<f32, 4>' has 'f32' lanes", ""},
        {"let _ = !a", "'!' requires Bool lanes; 'simd.Vector<f32, 4>' has 'f32' lanes", ""},
        {"var s: f32 = 1\n    s *= a",
         "lane-wise operators take two 'simd.Vector<f32, 4>' operands; found 'f32' and "
         "'simd.Vector<f32, 4>'",
         "a scalar operand works only in 'v * s', 's * v' and 'v / s'; repeat it into a vector "
         "with [s; 4] for other operators"},
    };
    for (const auto& budva : cases) {
        auto c = compile("import simd\nfunc main() {\n    let a: simd.Vector<f32, 4> = [1; 4]\n    "
                         "let b: simd.Vector<f32, 4> = [2; 4]\n    let i: simd.Vector<i32, 4> = "
                         "[3; 4]\n    let m: simd.Vector<Bool, 4> = [true; 4]\n    let _ = (a, "
                         "b, i, m)\n    " +
                         budva.body + "\n}\n");
        INFO(c->diagnostics.render_text(c->sources));
        auto diagnostic = find(*c, "E0203");
        REQUIRE(diagnostic);
        CHECK(diagnostic->message == budva.message);
        CHECK(diagnostic->notes == (budva.note.empty() ? std::vector<std::string>{}
                                                       : std::vector<std::string>{budva.note}));
    }
}

TEST_CASE("@ multiplies matrices and vectors with NumPy's shapes", "[vector][matrix]") {
    execute(R"(import core
import simd
typealias Mat23 = simd.Matrix<f32, 2, 3>
const ohrid: simd.Vector<i32, 3> = [1, 2, 3]
const kotor = ohrid @ ohrid
func sweep<const N: Int>(_ m: simd.Matrix<f64, N, N>, _ v: simd.Vector<f64, N>) -> f64 {
    return v @ m @ v
}
func main() -> Int {
    let m = Mat23(columns: [[1, 2, 3], [4, 5, 6]])
    let v: simd.Vector<f32, 2> = [1, 1]
    let column: simd.Vector<f32, 3> = m @ v
    let row: simd.Vector<f32, 2> = [1, 0, 1] @ m
    let square: simd.Matrix<f32, 2, 2> = m.transposed() @ m
    let dotted: f32 = row @ v
    let mixed = column + m @ v * 2
    print(column[0] + column[1] * 10 + column[2] * 100)
    print(row[0] * 10 + row[1])
    print(square.columns[0][0] + square.columns[1][1])
    print(dotted)
    print(mixed[2])
    print(kotor)
    let identity = simd.Matrix<f64, 3, 3>.identity()
    print(sweep(identity * 2.0, [1, 2, 3]))
    print((m.multiply(simd.Matrix<f32, 2, 2>.identity()) @ v)[1] == (m @ v)[1])
    return 67
}
)",
            {67, "975.0\n50.0\n91.0\n14.0\n27.0\n14\n28.0\ntrue\n"});
}

TEST_CASE("@ reports operand types and disagreeing shapes", "[vector][matrix][diagnostics]") {
    struct Case {
        std::string body, message, note;
    };
    std::vector<Case> cases{
        {"let _ = m @ v4",
         "the shapes of 'simd.Matrix<f32, 3, 4>' and 'simd.Vector<f32, 4>' do not agree for "
         "'@': 3 columns meet 4 lanes",
         ""},
        {"let _ = v4 @ m", "", ""},
        {"let _ = v3 @ v4",
         "the shapes of 'simd.Vector<f32, 3>' and 'simd.Vector<f32, 4>' do not agree for '@': "
         "3 lanes meet 4 lanes",
         ""},
        {"let _ = m @ m",
         "the shapes of 'simd.Matrix<f32, 3, 4>' and 'simd.Matrix<f32, 3, 4>' do not agree "
         "for '@': 3 columns meet 4 rows",
         ""},
        {"let _ = v3 @ w", "'@' needs one element type; found 'f32' and 'f64'", ""},
        {"let _ = 6 @ 7",
         "'@' multiplies simd.Matrix and simd.Vector values; found 'i64' and 'i64'",
         "multiply scalars and lanes with '*'"},
        {"let _ = m * m",
         "'simd.Matrix<f32, 3, 4>' does not conform to core.Multiply, required by '*'",
         "multiply matrices with 'a @ b' or 'a.multiply(b)'"},
    };
    for (const auto& izmir : cases) {
        auto c = compile("import simd\nfunc main() {\n    let m = simd.Matrix<f32, 3, "
                         "4>.identity()\n    let v3: simd.Vector<f32, 3> = [1; 3]\n    let v4: "
                         "simd.Vector<f32, 4> = [1; 4]\n    let w: simd.Vector<f64, 3> = [1; 3]\n "
                         "   let _ = (m, v3, v4, w)\n    " +
                         izmir.body + "\n}\n");
        INFO(c->diagnostics.render_text(c->sources));
        if (izmir.message.empty()) {
            CHECK(c->ok());
            continue;
        }
        auto diagnostic = find(*c, "E0203");
        REQUIRE(diagnostic);
        CHECK(diagnostic->message == izmir.message);
        CHECK(c->sources.text(diagnostic->span) == izmir.body.substr(8));
        if (!izmir.note.empty()) {
            CHECK(std::find(diagnostic->notes.begin(), diagnostic->notes.end(), izmir.note) !=
                  diagnostic->notes.end());
        }
    }
    auto generic = compile(R"(import simd
func kotor<const N: Int>(_ m: simd.Matrix<f32, N, 3>, _ v: simd.Vector<f32, 3>) -> simd.Vector<f32, 3> {
    return m @ v
}
func main() {}
)");
    auto shapes = find(*generic, "E0203");
    REQUIRE(shapes);
    CHECK(shapes->message == "the shapes of 'simd.Matrix<f32, N, 3>' and 'simd.Vector<f32, 3>' "
                             "do not agree for '@': N columns meet 3 lanes");
    auto line = compile("import simd\nfunc main() {\n    let a: simd.Vector<f32, 2> = [1, 2]\n    "
                        "let b = a\n        @ a\n    let _ = b\n}\n");
    REQUIRE(line->diagnostics.all().size() == 1);
    CHECK(line->diagnostics.all()[0].message ==
          "expected an expression, found '@'; the matrix product continues the line of its left "
          "operand, so end the previous line with '@'");
}

namespace {
std::string lanewise_math_program() {
    struct Function {
        const char* name;
        int arity;
        bool math;
    };
    const Function functions[] = {
        {"sqrt", 1, false},
        {"floor", 1, false},
        {"ceil", 1, false},
        {"trunc", 1, false},
        {"round", 1, false},
        {"round_even", 1, false},
        {"abs", 1, false},
        {"copy_sign", 2, false},
        {"minimum", 2, false},
        {"maximum", 2, false},
        {"minimum_number", 2, false},
        {"maximum_number", 2, false},
        {"fma", 3, false},
        {"exp", 1, true},
        {"exp2", 1, true},
        {"expm1", 1, true},
        {"log", 1, true},
        {"log2", 1, true},
        {"log10", 1, true},
        {"log1p", 1, true},
        {"sin", 1, true},
        {"cos", 1, true},
        {"tan", 1, true},
        {"asin", 1, true},
        {"acos", 1, true},
        {"atan", 1, true},
        {"atan2", 2, true},
        {"sinh", 1, true},
        {"cosh", 1, true},
        {"tanh", 1, true},
        {"cbrt", 1, true},
        {"hypot", 2, true},
        {"pow", 2, true},
        {"fast_exp", 1, true},
        {"fast_exp2", 1, true},
        {"fast_log", 1, true},
        {"fast_log2", 1, true},
        {"fast_sin", 1, true},
        {"fast_cos", 1, true},
        {"fast_tan", 1, true},
        {"fast_tanh", 1, true},
        {"fast_rsqrt", 1, true},
        {"fast_pow", 2, true},
    };
    std::ostringstream source;
    source << "import core\nimport math\nimport simd\n"
              "const constantLanes = core.sqrt(simd.Vector<f64, 3>(lanes: [2, 3, 5]))\n"
              "func same32(_ a: f32, _ b: f32) -> Bool { return core.bit_pattern32(a) == "
              "core.bit_pattern32(b) }\n"
              "func same64(_ a: f64, _ b: f64) -> Bool { return core.bit_pattern(a) == "
              "core.bit_pattern(b) }\n"
              "func main() -> Int {\n    var bad = 0\n"
              "    let x: simd.Vector<f32, 4> = [0.5, -2.25, 67.0, 0.0078125]\n"
              "    let y: simd.Vector<f32, 4> = [3.0, 0.75, -1.5, 2.0]\n"
              "    let z: simd.Vector<f32, 4> = [-0.0, 1.0e-3, 4.5, -7.0]\n"
              "    let p: simd.Vector<f64, 3> = [0.25, 1.5, 10.0]\n"
              "    let q: simd.Vector<f64, 3> = [2.0, -0.5, 0.125]\n"
              "    let r: simd.Vector<f64, 3> = [1.0, 0.0, -3.0]\n";
    for (const auto& f : functions) {
        std::string call = std::string(f.math ? "math." : "core.") + f.name;
        for (auto [vectors, count, same] :
             {std::tuple{"x, y, z", 4, "same32"}, std::tuple{"p, q, r", 3, "same64"}}) {
            std::string names = vectors;
            std::string a = names.substr(0, 1), b = names.substr(3, 1), c = names.substr(6, 1);
            std::string args = f.arity == 1   ? a
                               : f.arity == 2 ? a + ", " + b
                                              : a + ", " + b + ", " + c;
            source << "    let v_" << f.name << "_" << a << " = " << call << "(" << args << ")\n";
            for (int k = 0; k < count; ++k) {
                std::string lane = "[" + std::to_string(k) + "]";
                std::string scalar = f.arity == 1   ? a + lane
                                     : f.arity == 2 ? a + lane + ", " + b + lane
                                                    : a + lane + ", " + b + lane + ", " + c + lane;
                source << "    if !" << same << "(v_" << f.name << "_" << a << lane << ", " << call
                       << "(" << scalar << ")) { bad += 1 }\n";
            }
        }
    }
    source << "    for k in 0..<3 {\n        let lane: f64 = [2.0, 3.0, 5.0][k]\n        if "
              "!same64(constantLanes[k], core.sqrt(lane)) { bad += 1 }\n    }\n"
              "    print(bad)\n    return 67\n}\n";
    return source.str();
}
}

TEST_CASE("lane masks reduce, select, count and load in every execution", "[vector]") {
    execute(R"(
import core
import simd
func ohrid<T: core.Numeric, const N: Int>(_ a: simd.Vector<T, N>, _ b: simd.Vector<T, N>) -> Int {
    let less = simd.lanes_less(a, b)
    var expected: UInt = 0
    var first = N
    for i in 0..<N {
        if a.lanes[i] < b.lanes[i] {
            expected = expected | (UInt(1) << UInt(i))
            if first == N { first = i }
        }
    }
    if simd.lane_bits(less) != expected { return 1 }
    if simd.first_true_lane(less) != first { return 2 }
    if simd.any_lane(less) != (expected != 0) { return 3 }
    if simd.all_lanes(less) != (expected == (UInt(1) << UInt(N)) - 1) { return 4 }
    let picked = simd.select(less, a, b)
    for i in 0..<N {
        let wanted = if a.lanes[i] < b.lanes[i] { a.lanes[i] } else { b.lanes[i] }
        if picked.lanes[i] != wanted { return 5 }
    }
    return 0
}
func struga<const N: Int>(_ seed: Int) -> Int {
    var bytes = core.buffer<u8>(capacity: N)
    var other = core.buffer<u8>(capacity: N)
    for i in 0..<N {
        bytes.append(u8(truncating: seed * 31 + i * 7))
        other.append(u8(truncating: seed * 17 + i * 13))
    }
    let a = simd.load<u8, N>(bytes.span(), at: 0)
    let b = simd.load<u8, N>(other.span(), at: 0)
    return ohrid(a, b)
}
func main() -> Int {
    for seed in 0..<40 {
        let failed = struga<2>(seed) + struga<3>(seed) + struga<4>(seed) + struga<8>(seed) +
            struga<16>(seed)
        if failed != 0 { return failed }
        let x: simd.Vector<f32, 4> = [f32(seed % 3), 1, f32(seed % 5), 2]
        let y: simd.Vector<f32, 4> = [1, f32(seed % 4), 2, f32(seed % 2)]
        if ohrid(x, y) != 0 { return 20 }
        let p: simd.Vector<i32, 8> = [1, 2, -3, 4, 5, -6, 7, 0]
        let q: simd.Vector<i32, 8> = [1, i32(seed % 7) - 3, 0, 4, -5, 6, i32(seed % 9), 1]
        if ohrid(p, q) != 0 { return 21 }
    }
    // No lane, every lane, and a store read back at an offset.
    let none: simd.Vector<Bool, 16> = [false; 16]
    if simd.first_true_lane(none) != 16 || simd.lane_bits(none) != 0 { return 30 }
    let every: simd.Vector<Bool, 3> = [true; 3]
    if simd.lane_bits(every) != 7 || !simd.all_lanes(every) { return 31 }
    var out = core.buffer_repeating(i32(0), count: 8)
    simd.store(simd.Vector<i32, 4>(lanes: [6, 7, 60, 7]), into: out.mutable_span(), at: 3)
    let back = simd.load<i32, 4>(out.span(), at: 2)
    if back.lanes[0] != 0 || back.lanes[1] != 6 || back.lanes[3] != 60 || out[6] != 7 { return 32 }
    return 67
}
)");
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("mask reductions compile to vector instructions", "[vector][codegen]") {
    auto c = compile(R"(
import core
import simd
@inline(.never)
func ohrid_scan(_ bytes: ReadSpan<u8>) -> Int {
    var i = 0
    while bytes.count - i >= 16 {
        let block = simd.load<u8, 16>(bytes, at: i)
        if simd.any_lane(simd.lanes_greater_equal(block, [0x80; 16])) { return i }
        i += 16
    }
    return i
}
@inline(.never)
func struga_bits(_ a: simd.Vector<u8, 16>, _ b: simd.Vector<u8, 16>) -> UInt {
    return simd.lane_bits(simd.lanes_equal(a, b))
}
@inline(.never)
func bitola_pick(_ values: ReadSpan<i32>) -> simd.Vector<i32, 4> {
    let a = simd.load<i32, 4>(values, at: 0)
    let b = simd.load<i32, 4>(values, at: 4)
    return simd.select(simd.lanes_less(a, b), a, b)
}
func main() -> Int {
    // Keep both comparison inputs live through optimization. Two identical
    // splats let LLVM replace the entire lane mask with a constant.
    var bytes = core.buffer<u8>(capacity: 32)
    for i in 0..<32 { bytes.append(u8(i % 16)) }
    let a = simd.load<u8, 16>(bytes.span(), at: 0)
    let b = simd.load<u8, 16>(bytes.span(), at: 16)
    var values = core.buffer<i32>(capacity: 8)
    for i in 0..<8 { values.append(i32(truncating: (i * 67) % 13)) }
    let pick = bitola_pick(values.span())
    let scanned = ohrid_scan(bytes.span())
    return scanned + Int(truncating: struga_bits(a, b) & 1) + Int(pick.lanes[0]) + 34
}
)",
                     true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto emitted =
        emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::Assembly, 2, true});
    REQUIRE(emitted.success);
    auto body = [&](std::string_view name) {
        std::istringstream lines(emitted.bytes);
        std::string line, result;
        bool inside = false;
        while (std::getline(lines, line)) {
            if (!inside &&
                (line.starts_with("_yugo_Main_" + std::string(name) + "_") ||
                 line.starts_with("yugo_Main_" + std::string(name) + "_")) &&
                line.ends_with(":")) {
                inside = true;
            } else if (inside && line.find(".cfi_endproc") != std::string::npos) {
                break;
            } else if (inside) {
                result += line + "\n";
            }
        }
        return result;
    };
    auto scan = body("ohrid_scan"), bits = body("struga_bits"), pick = body("bitola_pick");
    INFO(scan);
    INFO(bits);
    INFO(pick);
    REQUIRE_FALSE(scan.empty());
    REQUIRE_FALSE(bits.empty());
    REQUIRE_FALSE(pick.empty());
    if (c->module.target.architecture == Architecture::X86_64) {
        CHECK(scan.find("pmovmskb") != std::string::npos);
        CHECK(bits.find("pcmpeqb") != std::string::npos);
        CHECK(bits.find("pmovmskb") != std::string::npos);
        CHECK(pick.find("pcmpgtd") != std::string::npos);
        CHECK(pick.find("pandn") != std::string::npos);
        CHECK(pick.find("por") != std::string::npos);
        for (const auto& code : {scan, bits, pick}) {
            CHECK(code.find("pextr") == std::string::npos);
        }
    } else {
        CHECK((scan.find("umaxv") != std::string::npos || scan.find("uminv") != std::string::npos));
        CHECK(bits.find("addv") != std::string::npos);
        auto count = [](const std::string& code, std::string_view what) {
            size_t n = 0;
            for (auto at = code.find(what); at != std::string::npos; at = code.find(what, at + 1)) {
                ++n;
            }
            return n;
        };
        for (const auto& code : {scan, bits, pick}) {
            CHECK(count(code, "umov") <= 1);
            CHECK(count(code, "strb") == 0);
        }
        CHECK(count(pick, "csel") == 0);
        CHECK((pick.find("smin.4s") != std::string::npos || pick.find("bsl") != std::string::npos ||
               pick.find("bif") != std::string::npos || pick.find("bit.") != std::string::npos));
    }
    auto run = concurrency_test::native(*c, 2);
    CHECK(run.exit_code == 67);
}
TEST_CASE("lane-wise operators are one vector instruction each", "[vector][codegen]") {
    const std::string source = R"(
import simd
@inline(.never)
func ohrid_axpy(_ a: f64, _ x: simd.Vector<f64, 4>, _ y: simd.Vector<f64, 4>) -> simd.Vector<f64, 4> {
    return -(a * x + y) / x
}
@inline(.never)
func struga_mix(_ a: simd.Vector<i32, 4>, _ b: simd.Vector<i32, 4>) -> simd.Vector<i32, 4> {
    return a + b * a - (~b ^ (a &* b))
}
func main() -> Int {
    let x: simd.Vector<f64, 4> = [1, 2, 4, 8]
    let a: simd.Vector<i32, 4> = [6, 7, 60, 7]
    return Int(ohrid_axpy(2, x, x).lanes[0]) + Int(struga_mix(a, a).lanes[1]) - 41
}
)";
    auto body = [](const std::string& ir, std::string_view name) {
        std::istringstream lines(ir);
        std::string line, result;
        bool inside = false;
        while (std::getline(lines, line)) {
            if (!inside && line.starts_with("define") &&
                line.find("@yugo_Main_" + std::string(name) + "_") != std::string::npos) {
                inside = true;
            } else if (inside && line == "}") {
                break;
            } else if (inside) {
                result += line + "\n";
            }
        }
        return result;
    };
    for (auto profile : {Profile::Release, Profile::Debug}) {
        CAPTURE(profile == Profile::Release);
        auto c = compile(source, true, profile);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto emitted =
            emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::LLVM, 0, true});
        REQUIRE(emitted.success);
        auto axpy = body(emitted.bytes, "ohrid_axpy"), mix = body(emitted.bytes, "struga_mix");
        INFO(axpy);
        INFO(mix);
        REQUIRE_FALSE(axpy.empty());
        REQUIRE_FALSE(mix.empty());
        for (auto vector : {"fmul <4 x double>", "fadd <4 x double>", "fneg <4 x double>",
                            "fdiv <4 x double>", "shufflevector"}) {
            CAPTURE(vector);
            CHECK(axpy.find(vector) != std::string::npos);
        }
        CHECK(axpy.find("fmul double") == std::string::npos);
        CHECK(mix.find("xor <4 x i32>") != std::string::npos);
        CHECK(mix.find("mul <4 x i32>") != std::string::npos);
        if (profile == Profile::Release) {
            CHECK(mix.find("add <4 x i32>") != std::string::npos);
            CHECK(mix.find("sub <4 x i32>") != std::string::npos);
            CHECK(mix.find("with.overflow") == std::string::npos);
        } else {
            CHECK(mix.find("llvm.sadd.with.overflow.i32") != std::string::npos);
            CHECK(mix.find("add <4 x i32>") == std::string::npos);
        }
        auto run = concurrency_test::native(*c, 2);
        CHECK(run.exit_code == 67);
    }
}
#endif

TEST_CASE("float functions apply lane by lane with the scalar bits", "[vector][math]") {
    execute(lanewise_math_program(), {67, "0\n"});
}
