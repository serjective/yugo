#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/driver.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;

static constexpr auto balkan_layouts = R"(
@c_opaque struct AnkaraHandle {}
@repr("C") @c_layout(size: 5, alignment: 1, natural_alignment: 1)
struct BelgradePacket {
    @c_field(offset: 0) var tag: u8
    @c_field(offset: 1) var count: u32
}
@repr("C") @c_layout(size: 4, alignment: 4)
struct SarajevoBits {
    @c_bitfield(offset: 0, bit: 0, width: 3) var flag: u32
    @c_bitfield(offset: 0, bit: 3, width: 5) var delta: i32
}
@repr("C") @c_layout(size: 32, alignment: 32, natural_alignment: 8)
struct IzmirAligned { @c_field(offset: 0) var value: UInt }
@repr("C") @c_layout(size: 8, alignment: 8)
union SkopjeChoice {
    @c_field(offset: 0) var word: UInt
    @c_field(offset: 0) var byte: u8
}
)";

static void native_balkan(Compilation& compilation, const std::string& helper = {},
                          const std::string& compiler = "/usr/bin/cc") {
#ifdef YUGO_HAS_LLVM
    INFO(compiler);
    for (unsigned optimization : {0u, 2u}) {
        TempDirectory belgrade_directory;
        auto object = belgrade_directory.path() / "belgrade.o";
        auto binary = belgrade_directory.path() / "belgrade";
        auto c_file = belgrade_directory.path() / "belgrade.c";
        auto emitted = emit_llvm(compilation.module, compilation.sources, compilation.diagnostics,
                                 {OutputKind::Object, optimization, true});
        INFO(compilation.diagnostics.render_text(compilation.sources));
        REQUIRE(emitted.success);
        std::string error;
        REQUIRE(write_file(object, emitted.bytes, error));
        std::vector<std::string> arguments{compiler,
                                           "-O" + std::to_string(optimization),
                                           object.string(),
                                           YUGO_TEST_RUNTIME,
                                           "-o",
                                           binary.string()};
        if (!helper.empty()) {
            REQUIRE(write_file(c_file, helper, error));
            arguments.push_back(c_file.string());
        }
        auto linked = run_process(arguments);
        INFO(linked.err);
        REQUIRE(linked.ok());
        auto execution = run_process({binary.string()});
        INFO(execution.err);
        REQUIRE(execution.ok());
    }
#else
    (void)compilation;
    (void)helper;
    (void)compiler;
#endif
}

TEST_CASE("ARM64 exchanges short vectors with C in both directions", "[ffi][simd][skopjemu]") {
    const std::string source = R"(
unsafe module
import simd
typealias Vardar = simd.Vector<u8, 16>
typealias Drina = simd.Vector<f32, 2>
@extern("C", name: "bitola") func bitola(_ nis: Vardar, _ izmir: Drina) -> Vardar
@export("C", name: "saray") func saray(_ nis: Vardar, _ izmir: Drina) -> Drina {
    assert(nis.lanes[0] == 7 && nis.lanes[15] == 67)
    return Drina(lanes: [izmir.lanes[1], izmir.lanes[0]])
}
func main() -> Int {
    let kotor = bitola(Vardar(lanes: [u8(7); 16]), Drina(lanes: [60.0, 7.0]))
    assert(kotor.lanes[0] == 60 && kotor.lanes[1] == 7 && kotor.lanes[15] == 67)
    return 0
}
)";
    CompileOptions options;
    options.load_module = [](std::string_view name) { return discover_module(name, {}, ""); };
    for (std::string triple : {"arm64-macos", "arm64-linux"}) {
        options.target.triple = triple;
        auto c = compile_for_host({{"skopje.yugo", source}}, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        if (target_is_host(c->module.target)) {
            native_balkan(*c, R"(
typedef unsigned char Vardar __attribute__((vector_size(16)));
typedef float Drina __attribute__((vector_size(8)));
extern Drina saray(Vardar, Drina);
Vardar bitola(Vardar nis, Drina izmir) {
    nis[15] += (unsigned char)izmir[0];
    Drina kotor = saray(nis, izmir);
    nis[0] = (unsigned char)kotor[1];
    nis[1] = (unsigned char)kotor[0];
    return nis;
}
)");
        }
    }
    for (const auto& [triple, lanes] :
         {std::pair{"x86_64-linux", "u8, 16"}, std::pair{"arm64-macos", "u8, 3"},
          std::pair{"arm64-linux", "i32, 8"}, std::pair{"arm64-macos", "Bool, 16"}}) {
        options.target.triple = triple;
        auto bad =
            std::string("unsafe module\nimport simd\n@extern(\"C\") func kars(_ a: simd.Vector<") +
            lanes + ">)\nfunc main() {}";
        auto c = compile_for_host({{"kars.yugo", bad}}, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        const auto& problem = c->diagnostics.all().front();
        CHECK(problem.code == "E0212");
        CHECK(c->sources.text(problem.span).find("simd.Vector") != std::string::npos);
        REQUIRE_FALSE(problem.notes.empty());
        CHECK(problem.notes.front().find("hosted ARM64") != std::string::npos);
    }
}

TEST_CASE("imported C layout preserves packed fields bitfields and representation copies",
          "[ffi][c-layout]") {
    auto source = std::string(balkan_layouts) + R"(
func main() -> Int {
    var belgrade = BelgradePacket(tag: 7, count: 60)
    belgrade.count = belgrade.count + 7
    let nis = belgrade
    assert(nis.tag == 7 && nis.count == 67)
    var sarajevo = SarajevoBits(flag: 3, delta: -7)
    assert(sarajevo.flag == 3 && sarajevo.delta == -7)
    sarajevo.flag = 67
    sarajevo.delta = 25
    assert(sarajevo.flag == 3 && sarajevo.delta == -7)
    let pristina = sarajevo
    assert(pristina.flag == 3 && pristina.delta == -7)
    let izmir = IzmirAligned(value: 67)
    assert(izmir.value == 67)
    unsafe {
        var skopje = SkopjeChoice(word: 0x1234)
        skopje.byte = 67
        let ohrid = skopje
        assert(ohrid.word == 0x1243)
    }
    let ankara: UnsafePointer<AnkaraHandle> = nil
    assert(ankara == nil)
    return 0
}
)";
    for (bool borrowing : {true, false}) {
        CompileOptions options;
        options.borrow_check = borrowing;
        auto compilation = compile_for_host({{"balkan.yugo", source}}, options);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        auto execution = mir::interpret(compilation->module);
        INFO(execution.error);
        INFO(compilation->sources.text(execution.trap_span));
        REQUIRE(execution.ok());
        CHECK(execution.result == 0);
        native_balkan(*compilation);
    }
}

TEST_CASE("imported C storage rejects invalid metadata and impossible addresses",
          "[ffi][c-layout][diagnostics]") {
    for (auto source :
         {"@c_opaque struct Ankara { var value: Int }",
          "@c_opaque struct Ankara {}\nfunc main() { let ankara = Ankara() }",
          "@c_opaque struct Ankara {}\nstruct Belgrade { var value: Ankara }",
          "@c_opaque struct Ankara {}\nunsafe func belgrade(_ ankara: UnsafePointer<Ankara>) { let "
          "nis = ankara.pointee }",
          "@repr(\"C\") @c_layout(size: 3, alignment: 2) struct Ankara { @c_field(offset: 0) var "
          "value: i16 }",
          "@repr(\"C\") @c_layout(size: 8, alignment: 8) struct Ankara { var value: Int }",
          "@repr(\"C\") @c_layout(size: 4, alignment: 4) struct Ankara { @c_bitfield(offset: 0, "
          "width: 0) var value: u32 }",
          "@repr(\"C\") @c_layout(size: 4, alignment: 4) struct Ankara { @c_bitfield(offset: 0, "
          "width: 33) var value: u32 }",
          "@repr(\"C\") @c_layout(size: 4, alignment: 4) struct Ankara { @c_field(offset: 1) var "
          "value: u32 }"}) {
        auto compilation = compile_for_host({{"ankara.yugo", source}});
        INFO(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE_FALSE(compilation->ok());
        for (const auto& diagnostic : compilation->diagnostics.all()) {
            CHECK(diagnostic.code != "E0901");
        }
    }
    for (auto expression : {"&belgrade.count", "borrow belgrade.count", "inout belgrade.count",
                            "&sarajevo.flag", "borrow sarajevo.delta"}) {
        auto source = std::string(balkan_layouts) + R"(
unsafe func main() {
    var belgrade = BelgradePacket(tag: 7, count: 60)
    var sarajevo = SarajevoBits(flag: 3, delta: -7)
    let nis = )" + expression +
                      "\n}\n";
        auto compilation = compile_for_host({{"nis.yugo", source}});
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE_FALSE(compilation->ok());
        CHECK(compilation->diagnostics.all()[0].code == "E0804");
    }
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("overaligned C call classification matches Clang through register exhaustion",
          "[ffi][c-layout][native]") {
    auto compilation = compile_for_host({{"ohrid.yugo", R"(
unsafe module
@repr("C") @c_layout(size: 16, alignment: 16, natural_alignment: 8)
struct Ankara { @c_field(offset: 0) var value: Int }
@repr("C") @c_layout(size: 16, alignment: 16, natural_alignment: 16)
struct Ohrid { @c_field(offset: 0) var ankara: Ankara }
@repr("C") @c_layout(size: 16, alignment: 16, natural_alignment: 4)
struct Sarajevo { @c_field(offset: 0) var a: f32; @c_field(offset: 4) var b: f32 }
@extern("C") func ankara(_ a: Int, _ value: Ankara) -> Ankara
@extern("C") func ohrid(_ a: Int, _ value: Ohrid) -> Ohrid
@extern("C") func sarajevo(_ a: Int, _ value: Sarajevo) -> Sarajevo
@extern("C") func belgrade(_ a: Int, _ b: Int, _ c: Int, _ d: Int, _ e: Int, _ f: Int, _ g: Int, _ value: Ankara) -> Ankara
func main() -> Int {
    assert(ankara(7, Ankara(value: 60)).value == 67)
    assert(ohrid(7, Ohrid(ankara: Ankara(value: 60))).ankara.value == 67)
    assert(sarajevo(7, Sarajevo(a: 60.0, b: 1.0)).a == 67.0)
    assert(belgrade(1, 2, 3, 4, 5, 6, 7, Ankara(value: 39)).value == 67)
    let nis: unsafe (Int, Ankara) -> Ankara = ankara
    assert(nis(7, Ankara(value: 60)).value == 67)
    return 0
}
)"}});
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    native_balkan(*compilation, R"(
struct __attribute__((aligned(16))) Ankara { long value; };
struct Ohrid { struct Ankara ankara; };
struct __attribute__((aligned(16))) Sarajevo { float a,b; };
struct Ankara ankara(long a, struct Ankara value) { value.value += a; return value; }
struct Ohrid ohrid(long a, struct Ohrid value) { value.ankara.value += a; return value; }
struct Sarajevo sarajevo(long a, struct Sarajevo value) { value.a += a; return value; }
struct Ankara belgrade(long a,long b,long c,long d,long e,long f,long g,struct Ankara value) { value.value += a+b+c+d+e+f+g; return value; }
)");
}

TEST_CASE("flexible C tails remain pointer-only and volatile scalars remain observable",
          "[ffi][c-layout][native]") {
    CompileOptions options;
    options.load_module = [](std::string_view name) {
        return discover_module(name, {}, YUGO_TEST_COMPILER);
    };
    auto compilation = compile_for_host({{"nis_tail.yugo", R"(
unsafe module
import raw
@repr("C") @c_layout(size: 4, alignment: 4)
struct NisTail {
    @c_field(offset: 0) var count: i32
    @c_tail(offset: 4) var values: [i32; 0]
}
@extern("C") func nis_tail() -> UnsafeMutablePointer<NisTail>
@extern("C") @c_volatile var ankara_register: i32
@extern("C") func sarajevo_register() -> CVolatileMutablePointer<i32>
func main() -> Int {
    let nis = nis_tail()
    assert(nis.pointee.count == 2)
    let values = raw.cast<[i32; 0], i32>(&nis.pointee.values)
    var sarajevo = raw.write_span<i32>(values, count: 2)
    sarajevo[1] = 67
    assert(sarajevo[0] == 60 && sarajevo[1] == 67)
    ankara_register = 67
    assert(ankara_register == 67)
    let ankara = sarajevo_register()
    ankara.pointee = 60
    assert(ankara.pointee == 60)
    return 0
}
)"}},
                                        options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    auto ir = emit_llvm(compilation->module, compilation->sources, compilation->diagnostics,
                        {OutputKind::LLVM, 2, true});
    REQUIRE(ir.success);
    CHECK(ir.bytes.find("load volatile i32") != std::string::npos);
    CHECK(ir.bytes.find("store volatile i32") != std::string::npos);
    native_balkan(*compilation, R"(
struct NisTail { int count; int values[]; };
struct NisStorage { int count; int values[2]; };
static struct NisStorage belgrade = {2, {60, 7}};
struct NisTail *nis_tail(void) { return (struct NisTail *)&belgrade; }
volatile int ankara_register;
volatile int *sarajevo_register(void) { return &ankara_register; }
)");
}

TEST_CASE("C external globals and promoted variadics use native storage and call conventions",
          "[ffi][c-variadic][native]") {
    auto source = R"(
unsafe module
@extern("C") var belgrade_count: i32
@extern("C") let ankara_limit: i32
@extern("C") var sarajevo_values: [i32; 3]
@extern("C") func nis_sum(_ count: i32, ...) -> f64
@extern("C") func izmir_check() -> i32
func main() -> Int {
    assert(ankara_limit == 67)
    belgrade_count = 67
    sarajevo_values[1] = 67
    assert(izmir_check() == 67)
    let skopje: i8 = -7
    let ohrid: u16 = 60
    let prizren: f32 = 13.0
    assert(nis_sum(4, skopje, ohrid, true, prizren) == 67.0)
    let nis: unsafe (i32, ...) -> f64 = nis_sum
    assert(nis(4, skopje, ohrid, true, prizren) == 67.0)
    return 0
}
)";
    auto compilation = compile_for_host({{"balkan_variadic.yugo", source}});
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    native_balkan(*compilation, R"(
#include <stdarg.h>
int belgrade_count = 0;
const int ankara_limit = 67;
int sarajevo_values[3] = {0, 0, 0};
int izmir_check(void) { return belgrade_count == 67 && sarajevo_values[1] == 67 ? 67 : 0; }
double nis_sum(int count, ...) {
    va_list nis; va_start(nis, count);
    int skopje = va_arg(nis, int);
    int ohrid = va_arg(nis, int);
    int ankara = va_arg(nis, int);
    double prizren = va_arg(nis, double);
    va_end(nis);
    return skopje + ohrid + ankara + prizren;
}
)");
}

TEST_CASE("imported C packed and bitfield records cross arm64 ABI boundaries",
          "[ffi][c-layout][native]") {
    auto source = std::string("unsafe module\n") + balkan_layouts + R"(
@extern("C") func belgrade_update(_ packet: BelgradePacket) -> BelgradePacket
@extern("C") func sarajevo_update(_ bits: SarajevoBits) -> SarajevoBits
@extern("C") func nis_callback(_ callback: unsafe (BelgradePacket) -> BelgradePacket, _ packet: BelgradePacket) -> BelgradePacket
@export("C", name: "ankara_update") func ankara_update(_ packet: BelgradePacket) -> BelgradePacket {
    return BelgradePacket(tag: packet.tag + 1, count: packet.count + 7)
}
func main() -> Int {
    let belgrade = belgrade_update(BelgradePacket(tag: 1, count: 60))
    assert(belgrade.tag == 2 && belgrade.count == 67)
    let sarajevo = sarajevo_update(SarajevoBits(flag: 3, delta: -7))
    assert(sarajevo.flag == 4 && sarajevo.delta == -6)
    let nis: unsafe (BelgradePacket) -> BelgradePacket = belgrade_update
    assert(nis(BelgradePacket(tag: 1, count: 60)).count == 67)
    assert(nis_callback(ankara_update, BelgradePacket(tag: 1, count: 60)).count == 67)
    return 0
}
)";
    auto compilation = compile_for_host({{"balkan.yugo", source}});
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    native_balkan(*compilation, R"(
struct __attribute__((packed)) BelgradePacket { unsigned char tag; unsigned int count; };
struct SarajevoBits { unsigned int flag:3; signed int delta:5; };
struct BelgradePacket belgrade_update(struct BelgradePacket belgrade) { ++belgrade.tag; belgrade.count += 7; return belgrade; }
struct SarajevoBits sarajevo_update(struct SarajevoBits sarajevo) { ++sarajevo.flag; ++sarajevo.delta; return sarajevo; }
struct BelgradePacket nis_callback(struct BelgradePacket (*ankara)(struct BelgradePacket), struct BelgradePacket belgrade) { return ankara(belgrade); }
)");
}
#endif

TEST_CASE("C external storage and variadic signatures enforce unsafe boundaries",
          "[ffi][c-variadic][diagnostics]") {
    for (auto source :
         {"@extern(\"C\") let ankara: Int\nfunc main() { print(ankara) }",
          "@extern(\"C\") var ankara: Int = 67", "@extern(\"C\") var ankara: String",
          "unsafe func ankara(_ value: i32, ...) {}", "typealias Ankara = (i32, ...) -> i32",
          "unsafe module\n@extern(\"C\") func ankara(_ value: i32, ...)\nfunc main() { ankara(67, "
          "\"nis\") }",
          "unsafe module\n@extern(\"C\") func ankara(_ value: i32, ...)\nfunc main() { ankara(67, "
          "nil) }",
          "unsafe module\n@extern(\"C\") func ankara(_ value: i32, ...)\nfunc main() { let nis: "
          "unsafe (i32) -> Void = ankara }"}) {
        auto compilation = compile_for_host({{"ankara.yugo", source}});
        INFO(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE_FALSE(compilation->ok());
        for (const auto& diagnostic : compilation->diagnostics.all()) {
            CHECK(diagnostic.code != "E0901");
        }
    }
}

TEST_CASE("MIR rejects corrupted imported C storage facts", "[ffi][mir][hardening]") {
    for (unsigned corruption = 0; corruption != 6; ++corruption) {
        CAPTURE(corruption);
        auto compilation = compile_for_host({{"balkan.yugo", std::string(balkan_layouts) + R"(
func main() -> Int {
    let belgrade = BelgradePacket(tag: 7, count: 67)
    let sarajevo = SarajevoBits(flag: 3, delta: -7)
    return Int(belgrade.count) + Int(sarajevo.delta)
}
)"}});
        REQUIRE(compilation->ok());
        auto& types = compilation->module.types;
        mir::TypeId belgrade, sarajevo;
        for (uint32_t index = 1; index < types.size(); ++index) {
            mir::TypeId id{index};
            if (types[id].kind != mir::TypeKind::Record) {
                continue;
            }
            const auto& layout = types.record(id).c_layout;
            if (layout.explicit_layout && layout.size == 5) {
                belgrade = id;
            }
            if (layout.explicit_layout && layout.size == 4) {
                sarajevo = id;
            }
        }
        REQUIRE(belgrade);
        REQUIRE(sarajevo);
        if (corruption == 0) {
            types.record(belgrade).fields[1].c_layout.offset = 5;
        }
        if (corruption == 1) {
            types.record(belgrade).c_layout.alignment = 3;
        }
        if (corruption == 2) {
            types.record(belgrade).c_layout.opaque = true;
        }
        if (corruption == 3) {
            types.record(belgrade).c_layout.flexible = true;
        }
        if (corruption == 4) {
            types.record(sarajevo).fields[0].c_layout.bit_width = 65;
        }
        if (corruption == 5) {
            types.record(sarajevo).fields[1].c_layout.bit_offset = 2;
        }
        Diagnostics diagnostics;
        bool valid = true;
        REQUIRE_NOTHROW(valid = mir::verify(compilation->module, diagnostics));
        CHECK_FALSE(valid);
        REQUIRE_FALSE(diagnostics.all().empty());
        CHECK(diagnostics.all()[0].code == "E0901");
    }
}

TEST_CASE("pointer conversions accept Void and opaque C pointees but not dynamic values",
          "[ffi][raw][native]") {
    CompileOptions options;
    options.load_module = [](std::string_view name) {
        return discover_module(name, {}, YUGO_TEST_COMPILER);
    };
    auto compilation = compile_for_host({{"ankara_thin.yugo", R"(
unsafe module
import raw
@c_opaque struct AnkaraHandle {}
func sofia<T: ?Sized & Thin>(_ pointer: *mut T) -> *mut Void { return raw.erase(pointer) }
func main() -> Int {
    var kotor: [u8; 2] = [60, 0]
    let erased = raw.erase(&kotor[0])
    let ankara = raw.from_void<AnkaraHandle>(erased)
    let bytes = raw.cast_const<AnkaraHandle, u8>(raw.as_const(ankara))
    assert(raw.read_copy(bytes) == 60)
    let again = raw.cast_const<Void, u8>(raw.cast_const<u8, Void>(bytes))
    assert(again == bytes && sofia(ankara) == erased)
    let mutable = raw.cast<Void, u8>(sofia(ankara))
    raw.replace(raw.offset(mutable, by: 1), with: 7)
    assert(Int(kotor[0]) + Int(kotor[1]) == 67)
    return raw.size_of<u8>() - 1
}
)"}},
                                        options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    auto execution = mir::interpret(compilation->module);
    INFO(execution.error);
    REQUIRE(execution.ok());
    CHECK(execution.result == 0);
    native_balkan(*compilation);

    auto first_error = [&](const std::string& body) {
        auto rejected =
            compile_for_host({{"ankara_thin.yugo",
                               "unsafe module\nimport raw\nprotocol Saz { func ses() -> Int }\n" +
                                   body + "\nfunc main() {}\n"}},
                             options);
        for (const auto& d : rejected->diagnostics.all()) {
            if (d.severity == Severity::Error) {
                return std::pair{d.code, d.message};
            }
        }
        return std::pair<std::string, std::string>{};
    };
    CHECK(first_error("func plovdiv<T: ?Sized>(_ p: *mut T) {}") ==
          std::pair<std::string, std::string>{"E0257",
                                              "a raw pointer to 'T' requires a sized or thin "
                                              "pointee"});
    CHECK(first_error("func varna() { let _ = raw.from_void<any Saz>(nil) }") ==
          std::pair<std::string, std::string>{
              "E0250", "'any Main.Saz' does not satisfy Thin (a sized type, Void or a C "
                       "pointer-only record)"});
    CHECK(first_error("func ruse<T: ?Sized & Thin>() -> Int { return raw.size_of<T>() }")
              .second.starts_with("'T' does not satisfy Sized"));

    auto& types = compilation->module.types;
    mir::TypeId opaque;
    for (uint32_t index = 1; index < types.size(); ++index) {
        mir::TypeId id{index};
        if (types[id].kind == mir::TypeKind::Record && types.record(id).c_layout.opaque) {
            opaque = id;
        }
    }
    REQUIRE(opaque);
    bool corrupted = false;
    for (auto& fn : compilation->module.functions) {
        for (auto& block : fn.blocks) {
            for (auto& in : block.instructions) {
                if (in.op == mir::Op::Raw && in.raw == cfg::RawOp::Size && !corrupted) {
                    in.element_type = {opaque.value};
                    corrupted = true;
                }
            }
        }
    }
    REQUIRE(corrupted);
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(compilation->module, diagnostics));
}

TEST_CASE("C linkage collisions and wrong binding targets are source diagnostics", "[ffi]") {
    for (auto source : {"@extern(\"C\", name: \"belgrade\") var nis: i32\n@extern(\"C\", name: "
                        "\"belgrade\") let ankara: i32\n",
                        "@extern(\"C\", name: \"belgrade\") var nis: i32\n@extern(\"C\", name: "
                        "\"belgrade\") unsafe func ankara()\n"}) {
        auto compilation = compile_for_host({{"belgrade.yugo", source}});
        CHECK_FALSE(compilation->ok());
        bool collision = false;
        for (const auto& diagnostic : compilation->diagnostics.all()) {
            CHECK(diagnostic.code != "E0901");
            collision |= diagnostic.code == "E0805";
        }
        CHECK(collision);
    }
    CompileOptions options;
    options.target.triple = "arm64-linux";
    auto compilation =
        compile({{"belgrade.yugo", "@c_target(\"arm64-macos\") const nis = true\n"}}, options);
    CHECK_FALSE(compilation->ok());
}

#if defined(YUGO_HAS_LLVM) && defined(__linux__) && defined(__x86_64__)
TEST_CASE("SysV C aggregate calls roll back register banks and preserve callbacks and varargs",
          "[ffi][x86-64][native]") {
    auto belgrade = compile_for_host({{"sysv.yugo", R"(
unsafe module
@repr("C") struct Ankara { var x: Int; var y: f64 }
@repr("C") struct Sarajevo { var x: f64; var y: Int }
@repr("C") struct Ohrid { var x: f64; var y: f64 }
@repr("C") struct Izmir { var x: Int; var y: Int; var z: Int }
@extern("C") func ankara(_ value: Ankara) -> Ankara
@extern("C") func sarajevo(_ value: Sarajevo) -> Sarajevo
@extern("C") func ohrid(_ value: Ohrid) -> Ohrid
@extern("C") func izmir(_ value: Izmir) -> Izmir
@extern("C") func skopje(_ a: Int, _ b: Int, _ c: Int, _ d: Int, _ e: Int, _ f: Int,
                        _ value: Ankara, _ tail: f64) -> f64
@extern("C") func nis(_ a: f64, _ b: f64, _ c: f64, _ d: f64, _ e: f64, _ f: f64,
                     _ g: f64, _ h: f64, _ value: Sarajevo, _ tail: Int) -> Int
@extern("C") func varna(_ count: i32, ...) -> Int
@extern("C") func tirana() -> Int
@export("C", name: "prizren") func prizren(_ value: Ankara) -> Ankara {
    return Ankara(x: value.x + 7, y: value.y + 7.0)
}
@export("C", name: "mostar") func mostar(_ value: Izmir) -> Izmir {
    return Izmir(x: value.x + 7, y: value.y + 7, z: value.z + 7)
}
func main() -> Int {
    let a = ankara(Ankara(x: 60, y: 60.0))
    let b = sarajevo(Sarajevo(x: 60.0, y: 60))
    let c = ohrid(Ohrid(x: 60.0, y: 60.0))
    let d = izmir(Izmir(x: 60, y: 60, z: 60))
    assert(a.x == 67 && a.y == 67.0 && b.x == 67.0 && b.y == 67)
    assert(c.x == 67.0 && c.y == 67.0 && d.x == 67 && d.y == 67 && d.z == 67)
    assert(skopje(1, 2, 3, 4, 5, 6, Ankara(x: 60, y: 60.0), 7.0) == 67.0)
    assert(nis(1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, Sarajevo(x: 60.0, y: 60), 7) == 67)
    let callback: unsafe (Ankara) -> Ankara = ankara
    assert(callback(Ankara(x: 60, y: 60.0)).x == 67)
    assert(varna(1, Ankara(x: 60, y: 7.0)) == 67)
    assert(tirana() == 67)
    return 0
}
)"}});
    INFO(belgrade->diagnostics.render_text(belgrade->sources));
    REQUIRE(belgrade->ok());
    const std::string ankara_helper = R"(
#include <stdarg.h>
struct Ankara { long x; double y; };
struct Sarajevo { double x; long y; };
struct Ohrid { double x, y; };
struct Izmir { long x, y, z; };
struct Ankara ankara(struct Ankara v) { v.x += 7; v.y += 7; return v; }
struct Sarajevo sarajevo(struct Sarajevo v) { v.x += 7; v.y += 7; return v; }
struct Ohrid ohrid(struct Ohrid v) { v.x += 7; v.y += 7; return v; }
struct Izmir izmir(struct Izmir v) { v.x += 7; v.y += 7; v.z += 7; return v; }
double skopje(long a,long b,long c,long d,long e,long f,struct Ankara v,double tail) {
    return a+b+c+d+e+f == 21 && v.x == 60 ? v.y + tail : 0;
}
long nis(double a,double b,double c,double d,double e,double f,double g,double h,struct Sarajevo v,long tail) {
    return a+b+c+d+e+f+g+h == 36 && v.x == 60 ? v.y + tail : 0;
}
long varna(int count, ...) {
    va_list args; va_start(args, count);
    struct Ankara v = va_arg(args, struct Ankara);
    va_end(args); return v.x + (long)v.y;
}
extern struct Ankara prizren(struct Ankara);
extern struct Izmir mostar(struct Izmir);
long tirana(void) {
    struct Ankara a = prizren((struct Ankara){60,60});
    struct Izmir b = mostar((struct Izmir){60,60,60});
    return a.x == 67 && a.y == 67 && b.x == 67 && b.y == 67 && b.z == 67 ? 67 : 0;
}
)";
    native_balkan(*belgrade, ankara_helper);
    native_balkan(*belgrade, ankara_helper, YUGO_TEST_CLANG);
}

TEST_CASE("SysV padding-only eightbytes follow Clang C bindings", "[ffi][x86-64][native]") {
    auto kotor = compile_for_host({{"kotor.yugo", R"(
unsafe module
@repr("C") @c_layout(size: 16, alignment: 8)
struct Kotor { @c_field(offset: 8) var nis: Int }
@extern("C") func kotor(_ value: Kotor) -> Kotor
func main() -> Int {
    unsafe { assert(kotor(Kotor(nis: 60)).nis == 67) }
    return 0
}
)"}});
    INFO(kotor->diagnostics.render_text(kotor->sources));
    REQUIRE(kotor->ok());
    // Clang and GCC disagree on unnamed bitfield padding; GCC clients must pass these
    // records by pointer.
    native_balkan(*kotor, R"(
struct Kotor { long :64; long nis; };
struct Kotor kotor(struct Kotor v) { v.nis += 7; return v; }
)",
                  YUGO_TEST_CLANG);
}
#endif
