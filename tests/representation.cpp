#include "collection_support.h"
#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>
#include <functional>
#include <regex>
#include <sstream>

using namespace yugo;

namespace {
std::unique_ptr<Compilation> represented(std::string source, std::string triple = {},
                                         bool checking = true, Profile profile = Profile::Debug) {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.borrow_check = checking;
    options.profile = profile;
    if (!triple.empty()) {
        options.target.triple = std::move(triple);
        return compile({{"representation.yugo", std::move(source)}}, options);
    }
    return compile_for_host({{"representation.yugo", std::move(source)}}, options);
}
bool contains(std::string_view text, std::string_view part) {
    return text.find(part) != std::string_view::npos;
}
const Diagnostic* first(const Compilation& c, std::string_view code) {
    for (const auto& d : c.diagnostics.all()) {
        if (d.code == code) {
            return &d;
        }
    }
    return nullptr;
}
#ifdef YUGO_HAS_LLVM
std::string emitted(Compilation& c, OutputKind kind, unsigned optimization,
                    DebugInfoLevel debug = DebugInfoLevel::None) {
    BackendOptions options{kind, optimization, true};
    options.debug_info = debug;
    auto output = emit_llvm(c.module, c.sources, c.diagnostics, options);
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(output.success);
    return output.bytes;
}
// Links the program with an optional C host compiled at -O2, where a Darwin callee relies on
// its caller's zero- and sign-extension of small integers.
ProcessResult native_run(Compilation& c, unsigned optimization, const std::string& host = {}) {
    TempDirectory temporary;
    auto object = temporary.path() / "representation.o", binary = temporary.path() / "program";
    auto bytes = emitted(c, OutputKind::Object, optimization);
    std::string error;
    REQUIRE(write_file(object, bytes, error));
    std::vector<std::string> command{"/usr/bin/cc",     "-O2", object.string(),
                                     YUGO_TEST_RUNTIME, "-o",  binary.string()};
    if (!host.empty()) {
        auto source = temporary.path() / "host.c";
        REQUIRE(write_file(source, host, error));
        command.push_back(source.string());
    }
    auto link = run_process(command, 120);
    INFO(link.err);
    REQUIRE(link.ok());
    return run_process({binary.string()}, 60);
}
#endif

const std::string executions = R"(unsafe module
import core
import raw
import sync

@repr(u8) enum Ohrid { case read = 1, write = 2, append }
@repr(i16) enum Bitola { case low = -3, middle = 5, high = 67 }
@repr(u32) enum Sivas { case first, second, third }
@repr(u64) enum Izmir: u64 { case small = 1, large = 18446744073709551615 }
@repr(i8) enum Edirne { case minus = -128, zero = 0, plus = 127 }
@repr("C", packed) struct Header { var kind: Ohrid; var length: u32; var flags: u16 }
@repr("C", packed) @align(2) struct Pair { var kind: u8; var length: u32 }
@repr("C", packed) struct Frame { var header: Header; var modes: [Ohrid; 3]; var tail: u64 }
@align(64) struct Line { var value: u64 }
@align(16) struct Wide { var a: u64; var b: u64 }
struct Holder { var tag: u8; var line: Line }
@align(4096) struct Table: ZeroValid { var entries: [u64; 4] }
@repr(transparent) struct Entry { var bits: u64 }
struct Sarajevo: ZeroValid { var count: Int; var next: *mut Sarajevo; var mode: Optional<Ohrid> }
@repr("C") struct Mostar { var lo: u16; var hi: u16; var tail: u32 }
struct Bursa: AnyBitsValid { var a: u8; var b: [u16; 2] }

static let default_mode: Ohrid = .write
static var frames: [Header; 2] = [Header(kind: .append, length: 7, flags: 1),
                                  Header(kind: .read, length: 8, flags: 2)]
static var bosphorus: Table = zeroed
static var edirne_zero: Edirne = zeroed

func describe(_ mode: Ohrid) -> Int {
    switch mode {
    case .read: return 10
    case .write: return 20
    case .append: return 30
    }
}
func level(_ value: Bitola) -> Int {
    switch value {
    case .low: return 1
    case .middle: return 2
    case .high: return 3
    }
}
func layouts() {
    assert(raw.size_of<Ohrid>() == 1 && raw.size_of<Bitola>() == 2)
    assert(raw.alignment_of<Bitola>() == 2 && raw.size_of<Sivas>() == 4)
    assert(raw.size_of<Izmir>() == 8 && raw.alignment_of<Edirne>() == 1)
    assert(raw.size_of<Header>() == 7 && raw.alignment_of<Header>() == 1)
    assert(raw.offset_of<Header>("length") == 1 && raw.offset_of<Header>("flags") == 5)
    assert(raw.size_of<Pair>() == 6 && raw.alignment_of<Pair>() == 2)
    assert(raw.size_of<Frame>() == 18 && raw.offset_of<Frame>("tail") == 10)
    assert(raw.size_of<Line>() == 64 && raw.alignment_of<Line>() == 64)
    assert(raw.stride_of<Line>() == 64 && raw.size_of<Wide>() == 16)
    // Holder places its 64-aligned line first (field placement), its tag after it.
    assert(raw.alignment_of<Wide>() == 16 && raw.offset_of<Holder>("line") == 0)
    assert(raw.offset_of<Holder>("tag") == 64)
    assert(raw.size_of<Holder>() == 128 && raw.size_of<Table>() == 4096)
    assert(raw.size_of<Entry>() == 8 && raw.alignment_of<Entry>() == 8)
}
func enums() {
    assert(describe(.write) == 20 && describe(Ohrid.from_raw_value(3) ?? .read) == 30)
    assert(Ohrid.append.raw_value() == 3 && Bitola.low.raw_value() == -3)
    assert(level(.high) == 3 && level(Bitola.from_raw_value(5) ?? .low) == 2)
    if case .some(_) = Bitola.from_raw_value(6) { assert(false) }
    assert(Sivas.third.raw_value() == 2 && Izmir.large.raw_value() == 18446744073709551615)
    assert(Edirne.minus.raw_value() == -128 && Edirne.plus.raw_value() == 127)
    assert(#case_index(of: Bitola.high) == 2 && #case_index(of: Ohrid.read) == 0)
    let maybe: Optional<Ohrid> = .some(.append)
    if case .some(let mode) = maybe { assert(mode.raw_value() == 3) } else { assert(false) }
    let cases = Bitola.all_cases()
    assert(cases[2].raw_value() == 67 && default_mode.raw_value() == 2)
    assert(frames[0].kind.raw_value() == 3 && frames[1].length == 8)
    if case .zero = edirne_zero {} else { assert(false) }
}
func packed() {
    var header = Header(kind: .write, length: 60, flags: 3)
    header.length += 1
    var frame = Frame(header: header, modes: [.read, .append, .write], tail: 67)
    frame.modes[1] = .write
    frame.tail -= 1
    let copy = raw.read_unaligned<Header>(raw.as_const(&frame.header))
    assert(copy.length == 61 && frame.header.flags == 3 && describe(frame.modes[1]) == 20)
    assert(frame.tail == 66 && describe(copy.kind) == 20)
    let pair = Pair(kind: 7, length: 60)
    assert(Int(pair.kind) + Int(pair.length) == 67)
}
func aligned() {
    let lines = [Line(value: 1), Line(value: 66)]
    assert(lines[0].value + lines[1].value == 67)
    var holder = Holder(tag: 1, line: Line(value: 67))
    assert(raw.is_aligned(raw.as_const(&holder.line), 64) && holder.tag == 1)
    assert(raw.is_aligned(raw.as_const(&bosphorus), 4096))
    bosphorus.entries[3] = 67
    assert(bosphorus.entries[3] == 67 && bosphorus.entries[0] == 0)
    let wide = Wide(a: 60, b: 7)
    assert(wide.a + wide.b == 67)
    let entry = Entry(bits: 0x67)
    assert(entry.bits == 103)
}
func markers() {
    let zero = raw.zero_value<Sarajevo>()
    assert(zero.count == 0)
    if case .some(_) = zero.mode { assert(false) }
    let counter = raw.zero_value<sync.Atomic<Int>>()
    assert(counter.load(ordering: .relaxed) == 0)
    let bytes: [u8; 9] = [0xff, 0x34, 0x12, 0x78, 0x56, 0x43, 0x00, 0x00, 0x00]
    let view = core.read_span(bytes)
    let mostar = raw.read_value<Mostar>(view, at: 1)
    assert(mostar.lo == 0x1234 && mostar.hi == 0x5678 && mostar.tail == 67)
    let bursa = raw.read_value<Bursa>(view, at: 0)
    assert(bursa.a == 0xff && bursa.b[0] == 0x7812 && bursa.b[1] == 0x4356)
    assert(raw.read_value<u32>(view, at: 5) == 67)
}
func main() -> Int {
    layouts()
    enums()
    packed()
    aligned()
    markers()
    return 67
}
)";
}

TEST_CASE("representation contracts agree in the interpreter and native code", "[representation]") {
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            CAPTURE(checking, profile == Profile::Release);
            auto c = represented(executions, {}, checking, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            size_t mostar_reads = 0;
            for (const auto& function : c->module.functions) {
                if (function.symbol.starts_with("yugo_raw_read_value_")) {
                    CHECK(function.inline_policy == cfg::InlinePolicy::Always);
                    ++mostar_reads;
                }
            }
            CHECK(mostar_reads >= 3);
            auto result = mir::interpret(c->module);
            INFO(result.error);
            REQUIRE(result.ok());
            CHECK(result.result == 67);
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                auto run = native_run(*c, optimization);
                INFO(run.err);
                CHECK(run.exit_code == 67);
            }
#endif
        }
    }
}

#ifdef YUGO_HAS_LLVM
namespace {
const std::string c_host = R"(#include <stddef.h>
#include <stdint.h>
struct __attribute__((packed)) header { uint8_t kind; uint32_t length; uint16_t flags; };
struct __attribute__((packed, aligned(2))) pair { uint8_t kind; uint32_t length; };
struct __attribute__((aligned(64))) line { uint64_t value; };
struct __attribute__((aligned(16))) wide { uint64_t a, b; };
struct holder { uint8_t tag; struct line line; };
struct __attribute__((packed, aligned(16))) dense { uint64_t a, b; };
int64_t c_layout(int64_t which) {
    switch (which) {
    case 0: return sizeof(struct header);
    case 1: return _Alignof(struct header);
    case 2: return offsetof(struct header, length);
    case 3: return offsetof(struct header, flags);
    case 4: return sizeof(struct pair);
    case 5: return _Alignof(struct pair);
    case 6: return sizeof(struct line);
    case 7: return _Alignof(struct line);
    case 8: return sizeof(struct wide);
    case 9: return _Alignof(struct wide);
    case 10: return sizeof(struct holder);
    case 11: return offsetof(struct holder, line);
    default: return -1;
    }
}
int64_t c_widen(int8_t grade) { return grade; }
int8_t c_negate(int8_t grade) { return (int8_t)-grade; }
uint16_t c_twice(uint16_t count) { return (uint16_t)(count * 2); }
double c_half(double meters) { return meters / 2; }
int64_t *c_next(int64_t *cursor) { return cursor + 1; }
uint8_t c_mode(uint8_t mode) { return (uint8_t)(mode + 1); }
int64_t c_bitola(int16_t value) { return value; }
int64_t c_level(uint8_t mode) { return mode * 10; }
struct wide c_wide(int64_t a, struct wide value) { value.a += a; value.b -= 1; return value; }
int64_t c_dense(struct dense value) { return value.a + value.b; }
struct dense c_dense_make(int64_t a) {
    struct dense value = {a, 1};
    return value;
}
int64_t c_header(struct header *header) {
    int64_t seen = header->length + header->kind;
    header->length = 1067;
    header->flags = 9;
    return seen;
}
extern int64_t ohrid_widen(int8_t);
extern int16_t ohrid_bitola(int16_t);
extern double ohrid_meters(double);
int64_t c_calls_yugo(void) {
    return ohrid_widen(-5) + ohrid_bitola(-3) + (int64_t)ohrid_meters(3.5);
}
)";
const std::string c_program = R"(unsafe module
import raw

@repr(u8) enum Ohrid { case read = 1, write = 2, append }
@repr(i16) enum Bitola { case low = -3, middle = 5, high = 67 }
@repr(transparent) struct Grade { var value: i8 }
@repr(transparent) struct Count { var value: u16 }
@repr(transparent) struct Meters { var value: f64 }
@repr(transparent) struct Cursor { var at: *mut Int }
@repr(transparent) struct Level { var mode: Ohrid }
@repr("C", packed) struct Header { var kind: Ohrid; var length: u32; var flags: u16 }
@repr("C", packed) @align(2) struct Pair { var kind: u8; var length: u32 }
@repr("C") @align(64) struct Line { var value: u64 }
@repr("C") @align(16) struct Wide { var a: u64; var b: u64 }
@repr("C") struct Holder { var tag: u8; var line: Line }
@repr("C", packed) @align(16) struct Dense { var a: u64; var b: u64 }

@extern("C") func c_layout(_ which: Int) -> Int
@extern("C") func c_widen(_ grade: Grade) -> Int
@extern("C") func c_negate(_ grade: Grade) -> Grade
@extern("C") func c_twice(_ count: Count) -> Count
@extern("C") func c_half(_ meters: Meters) -> Meters
@extern("C") func c_next(_ cursor: Cursor) -> Cursor
@extern("C") func c_mode(_ mode: Ohrid) -> Ohrid
@extern("C") func c_bitola(_ value: Bitola) -> Int
@extern("C") func c_level(_ level: Level) -> Int
@extern("C") func c_wide(_ a: Int, _ value: Wide) -> Wide
@extern("C") func c_dense(_ value: Dense) -> Int
@extern("C") func c_dense_make(_ a: Int) -> Dense
@extern("C") func c_header(_ header: *mut Header) -> Int
@extern("C") func c_calls_yugo() -> Int

@export("C", name: "ohrid_widen")
func ohrid_widen(_ grade: Grade) -> Int { return Int(grade.value) }
@export("C", name: "ohrid_bitola")
func ohrid_bitola(_ value: Bitola) -> Bitola {
    if case .low = value { return .high }
    return .low
}
@export("C", name: "ohrid_meters")
func ohrid_meters(_ meters: Meters) -> Meters { return Meters(value: meters.value * 2.0) }

func main() -> Int {
    let mine = [raw.size_of<Header>(), raw.alignment_of<Header>(), raw.offset_of<Header>("length"),
                raw.offset_of<Header>("flags"), raw.size_of<Pair>(), raw.alignment_of<Pair>(),
                raw.size_of<Line>(), raw.alignment_of<Line>(), raw.size_of<Wide>(),
                raw.alignment_of<Wide>(), raw.size_of<Holder>(), raw.offset_of<Holder>("line")]
    for which in 0..<12 {
        assert(c_layout(which) == mine[which])
    }
    assert(c_widen(Grade(value: -5)) == -5 && c_negate(Grade(value: -67)).value == 67)
    assert(c_twice(Count(value: 40000)).value == 14464)
    assert(c_half(Meters(value: 134.0)).value == 67.0)
    var values: [Int; 2] = [1, 67]
    assert(c_next(Cursor(at: &values[0])).at.pointee == 67)
    assert(c_mode(.write).raw_value() == 3 && c_bitola(.low) == -3)
    assert(c_level(Level(mode: .append)) == 30)
    let wide = c_wide(7, Wide(a: 60, b: 1))
    assert(wide.a == 67 && wide.b == 0)
    let dense = c_dense_make(66)
    assert(c_dense(Dense(a: 60, b: 7)) == 67 && dense.a + dense.b == 67)
    var header = Header(kind: .write, length: 65, flags: 0)
    assert(c_header(&header) == 67 && header.length == 1067 && header.flags == 9)
    assert(c_calls_yugo() == 69)
    return 67
}
)";
std::string c_signature(const std::string& ir, const std::string& name) {
    std::smatch match;
    std::regex line("(declare|define)([^\\n@]*) (\\S+) @" + name + "\\(([^)]*)\\)");
    if (!std::regex_search(ir, match, line)) {
        return "<missing " + name + ">";
    }
    auto prefix = match[2].str();
    auto result = (contains(prefix, "signext")   ? "signext "
                   : contains(prefix, "zeroext") ? "zeroext "
                                                 : "") +
                  match[3].str();
    auto parameters = std::regex_replace(match[4].str(), std::regex(" ?(noundef|%[\\w.]+)"), "");
    return result + "(" + parameters + ")";
}
}

TEST_CASE("C sees the same layouts and passes wrappers and repr enums as their fields",
          "[representation][c-abi]") {
    for (unsigned optimization : {0u, 2u}) {
        CAPTURE(optimization);
        auto c = represented(c_program);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto run = native_run(*c, optimization, c_host);
        INFO(run.err);
        CHECK(run.exit_code == 67);
    }
    TempDirectory temporary;
    std::string error;
    auto source = temporary.path() / "host.c";
    REQUIRE(write_file(source, c_host, error));
    for (std::string triple : {"aarch64-apple-darwin", "aarch64-unknown-linux-gnu"}) {
        CAPTURE(triple);
        auto c = represented(c_program, triple);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto ir = emitted(*c, OutputKind::LLVM, 0);
        auto clang = run_process({YUGO_TEST_CLANG, "--target=" + triple, "-S", "-emit-llvm", "-O0",
                                  "-ffreestanding", "-o", "-", source.string()},
                                 60);
        INFO(clang.err);
        REQUIRE(clang.ok());
        for (const auto& name : {"c_widen", "c_negate", "c_twice", "c_half", "c_next", "c_mode",
                                 "c_bitola", "c_level", "c_wide", "c_dense", "c_dense_make",
                                 "c_header"}) {
            CAPTURE(name);
            auto signature = c_signature(ir, name);
            CHECK_FALSE(contains(signature, "<missing"));
            CHECK(signature == c_signature(clang.out, name));
        }
    }
}

TEST_CASE("repr enums are their integer, aligned records carry their alignment",
          "[representation]") {
    auto c = represented(R"(@repr(u8) enum Ohrid { case read = 1, write = 2, append }
@repr(i16) enum Bitola { case low = -3, middle = 5, high = 67 }
@align(64) struct Line { var value: u64 }
@export("C", name: "ohrid_bits")
func ohrid_bits(_ mode: Ohrid) -> u8 { return mode.raw_value() }
@export("C", name: "bitola_level")
func bitola_level(_ value: Bitola) -> Int {
    switch value {
    case .low: return 1
    case .middle: return 2
    case .high: return 3
    }
}
@export("C", name: "line_value")
func line_value(_ value: u64) -> u64 {
    let lines = [Line(value: value), Line(value: 1)]
    return lines[0].value + lines[1].value
}
)",
                         "aarch64-unknown-linux-gnu");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto debug = emitted(*c, OutputKind::LLVM, 0, DebugInfoLevel::Full);
    CHECK(contains(debug, "type { i64, [0 x <8 x i64>] }"));
    CHECK(contains(debug, "!DIEnumerator(name: \"low\", value: -3)"));
    CHECK(contains(debug, "!DIEnumerator(name: \"append\", value: 3, isUnsigned: true)"));
    CHECK(std::regex_search(debug, std::regex("DW_TAG_enumeration_type, name: \"Bitola\"[^\\n]*"
                                              "size: 16")));
    CHECK(std::regex_search(debug, std::regex("DW_TAG_structure_type, name: \"Line\"[^\\n]*"
                                              "size: 512, align: 512")));
    auto optimized = emitted(*c, OutputKind::LLVM, 2);
    CHECK(std::regex_search(optimized,
                            std::regex("@ohrid_bits\\(i8[^)]*%0\\)[^{]*\\{[^}]*ret i8 %0")));
    std::smatch level;
    REQUIRE(std::regex_search(optimized, level, std::regex("@bitola_level\\([^}]*\\}")));
    CHECK(contains(level.str(), "icmp eq i16 %0, 5"));
    CHECK(contains(level.str(), "icmp eq i16 %0, -3"));
    CHECK_FALSE(contains(level.str(), "case.index"));
}

TEST_CASE("representation contracts report precise diagnostics", "[representation][diagnostics]") {
    struct Case {
        std::string source, code, message, span;
    };
    const std::vector<Case> cases{
        {"@repr(packed) struct Kotor { var x: u8 }", "E0846", "write @repr(\"C\", packed)", "repr"},
        {"@repr(u8) struct Kotor { var x: u8 }", "E0846", "apply to enums", "repr"},
        {"@repr(\"C\", tight) struct Kotor { var x: u8 }", "E0846",
         "a struct's @repr is \"C\", (\"C\", packed), transparent or ordered", "repr"},
        {"@repr(\"C\", ordered) struct Kotor { var x: u8 }", "E0846",
         "a struct's @repr is \"C\", (\"C\", packed), transparent or ordered", "repr"},
        {"@repr(ordered) @repr(\"C\") struct Kotor { var x: u8 }", "E0846",
         "a declaration takes one @repr", "repr"},
        {"@repr(ordered) union Kotor { var a: u8; var b: u32 }", "E0846",
         "@repr(ordered) applies to structs: a union's members all start at 0", "repr"},
        {"@repr(ordered) enum Kotor { case a }", "E0846",
         "@repr(ordered) applies to structs; an enum's @repr is an integer type", "repr"},
        {"@repr(\"C\") @repr(\"C\") struct Kotor { var x: u8 }", "E0846",
         "a declaration takes one @repr", "repr"},
        {"@repr(f32) enum Kotor { case a }", "E0846", "an enum's @repr is an integer type", "repr"},
        {"@repr(u8) enum Kotor: u16 { case a }", "E0846",
         "the raw type 'u16' differs from the enum's @repr(u8)", "u16"},
        {"@repr(u8) enum Kotor { case a(Int) }", "E0846",
         "a case of a @repr enum cannot have a payload", "a(Int)"},
        {"@repr(u8) enum Kotor {}", "E0846", "a @repr enum has at least one case", "u8"},
        {"@repr(u8) enum Kotor { case a = 255, b }", "E0238", "overflows 'u8'", "b"},
        {"@repr(u8) noncopyable enum Kotor { case a = 1 }", "E0846",
         "an enum with raw values is Copyable", ""},
        {"noncopyable enum Kotor: u8 { case a = 1 }", "E0238",
         "an enum with raw values is Copyable", ""},
        {"@repr(transparent) struct Kotor { var a: u32; var b: u32 }", "E0846",
         "exactly one stored field, not 2", ""},
        {"@repr(transparent) struct Kotor<T> { var a: T }", "E0846",
         "transparent structs are nongeneric", ""},
        {"@repr(transparent) @align(16) struct Kotor { var a: u32 }", "E0846",
         "a transparent struct has its field's alignment", ""},
        {"@align(48) struct Kotor { var a: u32 }", "E0844", "power of two", "48"},
        {"@align(16) enum Kotor { case a }", "E0844",
         "applies to functions, static variables, structs and unions", "align"},
        {"@repr(\"C\", packed) struct Kotor<T> { var a: T }", "E0282", "C records must be concrete",
         ""},
        {"struct Kotor: ZeroValid { var name: StaticString }", "E0846",
         "field 'name' of type 'StaticString' is not ZeroValid", "var name"},
        {"struct Kotor: AnyBitsValid { var ok: Bool }", "E0846",
         "field 'ok' of type 'Bool' is not AnyBitsValid", "var ok"},
        {"struct Kotor: AnyBitsValid { var a: u8\n deinit {} }", "E0846",
         "AnyBitsValid types are BitwiseCopyable", "AnyBitsValid"},
        {"enum Kotor: AnyBitsValid { case a }", "E0846", "enums are never AnyBitsValid",
         "AnyBitsValid"},
        {"@repr(u8) enum Kotor: ZeroValid { case a = 1 }", "E0846", "no case has raw value 0",
         "ZeroValid"},
        {"struct Kotor { var a: u8 }\nextension Kotor: ZeroValid {}", "E0251",
         "validity markers belong in the type's declaration", "ZeroValid"},
        {"import raw\nstruct Kotor { var a: u8 }\nfunc main() { _ = raw.zero_value<Kotor>() }",
         "E0250", "does not satisfy ZeroValid (all-zero bits are a value)", ""},
        {"import raw\nimport core\nfunc main() { let b: [u8; 1] = [1]\n"
         " _ = raw.read_value<Bool>(core.read_span(b), at: 0) }",
         "E0250", "does not satisfy AnyBitsValid (every bit pattern is a value)", ""},
        {"struct Kotor { var a: u8 }\nstatic var ohrid: Kotor = zeroed", "E0843",
         "'Main.Kotor' is not ZeroValid", ""},
        {"unsafe module\n@repr(\"C\", packed) struct Kotor { var a: u8; var b: u64 }\n"
         "func main() { var k = Kotor(a: 1, b: 2)\n let p: *mut u64 = &k.b\n _ = p }",
         "E0804", "", "k.b"},
    };
    for (const auto& ohrid : cases) {
        CAPTURE(ohrid.source);
        auto c = represented(ohrid.source +
                             (contains(ohrid.source, "func main") ? "" : "\nfunc main() {}"));
        INFO(c->diagnostics.render_text(c->sources));
        auto diagnostic = first(*c, ohrid.code);
        REQUIRE(diagnostic);
        CHECK(contains(diagnostic->message, ohrid.message));
        if (!ohrid.span.empty()) {
            CHECK(c->sources.text(diagnostic->span) == ohrid.span);
        }
        CHECK(contains(c->diagnostics.render_json(c->sources), "\"code\":\"" + ohrid.code + "\""));
    }
    auto c =
        represented("struct Kotor: ZeroValid {\n    var name: StaticString\n}\nfunc main() {}");
    auto diagnostic = first(*c, "E0846");
    REQUIRE(diagnostic);
    REQUIRE(diagnostic->labels.size() == 1);
    CHECK(c->sources.text(diagnostic->labels[0].span) == "ZeroValid");
    auto reflected = represented(R"(@repr(u8) enum Ohrid { case read = 1 }
@repr(i8) enum Bitola { case low = -1, zero = 0 }
struct Bursa: AnyBitsValid { var a: u8 }
func main() -> Int {
    var total = 0
    if #conforms(Bursa, AnyBitsValid) { total += 1 }
    if #conforms(Bursa, ZeroValid) { total += 1 }
    if #conforms(Optional<StaticString>, ZeroValid) { total += 1 }
    if #conforms(Bitola, ZeroValid) { total += 1 }
    if #conforms(Ohrid, ZeroValid) { total += 100 }
    if #conforms(*mut Int, AnyBitsValid) { total += 100 }
    if #conforms(Bool, AnyBitsValid) { total += 100 }
    if #conforms(StaticString, ZeroValid) { total += 100 }
    return total + 63
}
)");
    INFO(reflected->diagnostics.render_text(reflected->sources));
    REQUIRE(reflected->ok());
    auto result = mir::interpret(reflected->module);
    INFO(result.error);
    CHECK(result.result == 67);
}

#endif

TEST_CASE("repr enums cannot reach device code yet", "[representation][gpu]") {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.target.triple = "arm64-macos";
    auto c = compile_for_host({{"representation.yugo", R"(import gpu
@repr(u8) enum Ohrid { case read = 1, write = 2 }
func budva(_ mode: Ohrid) -> f32 { return f32(mode.raw_value()) }
@kernel
func kotor(_ t: gpu.ThreadInfo, _ x: ReadSpan<f32>, _ y: gpu.GridWrite<f32>) {
    y.write(t.global_index, budva(.write) + x[0])
}
func main() {}
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    auto diagnostic = first(*c, "E0603");
    REQUIRE(diagnostic);
    CHECK(contains(diagnostic->message, "values of type 'Main.Ohrid' cannot exist on the GPU"));
}
TEST_CASE("the interpreter rejects bits that are no value", "[representation]") {
    const std::pair<std::string, std::string> cases[] = {
        {"var byte: u8 = 7\nlet mode = raw.read_copy<Ohrid>(raw.cast_const<u8, "
         "Ohrid>(raw.as_const(&byte)))\n"
         "_ = mode",
         "invalid enum representation: 7 is no case of Main.Ohrid"},
        {"var storage = raw.uninit<[u8; 8]>()\nlet first = raw.cast<[u8; 8], "
         "u8>(raw.uninit_pointer(&storage))\n"
         "let view = raw.read_span<u8>(raw.as_const(first), count: 8)\n_ = "
         "raw.read_value<u32>(view, at: 0)",
         "uninitialized"},
        {"let bytes: [u8; 2] = [1, 2]\n_ = raw.read_value<u32>(core.read_span(bytes), at: 0)",
         "read_value outside its byte span"},
    };
    for (const auto& [body, message] : cases) {
        CAPTURE(body);
        std::string indented;
        std::istringstream lines(body);
        for (std::string line; std::getline(lines, line);) {
            indented += "    " + line + "\n";
        }
        auto c = represented("unsafe module\nimport core\nimport raw\n"
                             "@repr(u8) enum Ohrid { case read = 1, write = 2 }\n"
                             "func main() -> Int {\n" +
                             indented + "    return 0\n}\n");
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        CHECK_FALSE(result.ok());
        CHECK(contains(result.error, message));
    }
}

TEST_CASE("MIR rejects malformed representation contracts", "[representation][mir][hardening]") {
    auto c = represented(R"(@repr(u8) enum Ohrid { case read = 1, write = 2 }
enum Shape { case point; case square(Int) }
@repr(transparent) struct Entry { var bits: u64 }
struct Pair { var a: u32; var b: u32 }
@align(64) struct Line { var value: u64 }
@repr("C", packed) struct Header { var kind: u8; var length: u32 }
func main() -> Int {
    let shape = Shape.square(60)
    let header = Header(kind: 1, length: 2)
    let pair = Pair(a: 1, b: 1)
    let line = Line(value: 1)
    switch shape {
    case .point: return 0
    case .square(let side): return side + Int(Ohrid.write.raw_value()) + Int(Entry(bits: 1).bits) +
        Int(header.length) + Int(pair.a) + Int(line.value)
    }
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto named = [](mir::Module& m, std::string_view name) {
        auto id = m.types.named(std::string("Main.") + std::string(name));
        REQUIRE(id);
        return id;
    };
    auto find = [](mir::Module& m, cfg::RawOp op) -> mir::Instruction& {
        for (auto& function : m.functions) {
            for (auto& block : function.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == mir::Op::Raw && in.raw == op) {
                        return in;
                    }
                }
            }
        }
        throw std::logic_error("test needs the operation");
    };
    const std::vector<std::function<void(mir::Module&)>> mutations{
        [&](auto& m) {
            auto& shape = m.types.enumeration(named(m, "Shape"));
            shape.representation = mir::builtin(mir::Builtin::U8);
            shape.raw_values = {0, 1};
        },
        [&](auto& m) { m.types.enumeration(named(m, "Ohrid")).raw_values = {1, 1}; },
        [&](auto& m) { m.types.enumeration(named(m, "Ohrid")).raw_values = {1, 300}; },
        [&](auto& m) { m.types.enumeration(named(m, "Ohrid")).raw_values = {1}; },
        [&](auto& m) {
            m.types.enumeration(named(m, "Ohrid")).representation = mir::builtin(mir::Builtin::F64);
        },
        [&](auto& m) { m.types.enumeration(named(m, "Ohrid")).representation = {}; },
        [&](auto& m) { m.types.record(named(m, "Pair")).transparent = true; },
        [&](auto& m) { m.types.record(named(m, "Line")).alignment = 48; },
        [&](auto& m) { m.types.record(named(m, "Header")).alignment = 16; },
        [&](auto& m) { m.types.record(named(m, "Entry")).alignment = 16; },
        [&](auto& m) { find(m, cfg::RawOp::EnumBits).element_type = {named(m, "Shape").value}; },
        [&](auto& m) {
            find(m, cfg::RawOp::EnumBits).target_type = {mir::builtin(mir::Builtin::U16).value};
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
    }
}
