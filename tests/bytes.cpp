#include "collection_support.h"
#include "concurrency_support.h"
#include "object_audit.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include <catch2/catch_test_macros.hpp>
#include <sstream>

using namespace yugo;

TEST_CASE("typed span copies reject managed owners", "[bytes][diagnostics]") {
    auto plovdiv = collection_test::compile_source(R"(
import core
func plovdiv(_ nis: WriteSpan<Shared<Int>>, _ ohrid: ReadSpan<Shared<Int>>) -> Bool {
    return core.copy_elements(consume nis, from: ohrid)
}
func main() {}
)");
    INFO(plovdiv->diagnostics.render_text(plovdiv->sources));
    REQUIRE_FALSE(plovdiv->ok());
    REQUIRE(plovdiv->diagnostics.all().size() == 1);
    const auto& edirne = plovdiv->diagnostics.all().front();
    CHECK(edirne.code == "E0250");
    CHECK(edirne.message.find("BitwiseCopyable") != std::string::npos);
}

TEST_CASE("byte operations agree with byte loops everywhere", "[bytes][native]") {
    collection_test::execute(R"(
import core
import builtin
func belgrade_compare(_ a: ReadSpan<u8>, _ b: ReadSpan<u8>) -> Int {
    let shorter = core.min(a.count, b.count)
    for i in 0..<shorter {
        if a[i] < b[i] { return -1 }
        if a[i] > b[i] { return 1 }
    }
    if a.count < b.count { return -1 }
    if a.count > b.count { return 1 }
    return 0
}
func belgrade_find(_ a: ReadSpan<u8>, _ from: Int, _ byte: u8, _ ascii: Bool) -> Int {
    var i = from
    while i < a.count {
        if (ascii && a[i] >= 0x80) || (!ascii && a[i] == byte) { return i }
        i += 1
    }
    return a.count
}
func main() -> Int {
    var izmir = core.buffer<u8>(capacity: 44)
    for i in 0..<44 { izmir.append(u8(truncating: (i * 37 + 11) % 7 + 0x41)) }
    var ankara = core.buffer<u8>(capacity: 44)
    for i in 0..<44 { ankara.append(izmir[i]) }
    let changes = [u8(0), u8(0x41), u8(0x7F), u8(0x80), u8(0xC3), u8(0xFF)]
    // Lengths around each step: none, bytes, a word, one and two 16-byte steps, with tails.
    let lengths = [0, 1, 7, 8, 9, 15, 16, 17, 23, 24, 25, 31, 32, 33]
    for start in 0..<3 {
        for count in lengths {
            let a = builtin.slice_read<u8>(izmir.span(), start, count)
            if !builtin.bytes_equal(a, builtin.slice_read<u8>(ankara.span(), start, count)) { return 1 }
            if builtin.compare_bytes(a, a) != 0 { return 2 }
            if count > 0 {
                let shorter = builtin.slice_read<u8>(izmir.span(), start, count - 1)
                if builtin.bytes_equal(shorter, a) { return 3 }
                if builtin.compare_bytes(shorter, a) != -1 || builtin.compare_bytes(a, shorter) != 1 { return 4 }
            }
            for at in 0..<count {
                let saved = ankara[start + at]
                for change in changes {
                    if change == saved { continue }
                    ankara[start + at] = change
                    let b = builtin.slice_read<u8>(ankara.span(), start, count)
                    if builtin.bytes_equal(a, b) { return 5 }
                    if builtin.compare_bytes(a, b) != belgrade_compare(a, b) { return 6 }
                    if builtin.compare_bytes(b, a) != belgrade_compare(b, a) { return 7 }
                    // Searches from the start, the change, just past it and the end.
                    for from in [0, at, at + 1, count] {
                        if builtin.find_non_ascii(b, from) != belgrade_find(b, from, 0, true) { return 8 }
                        if builtin.find_byte(b, from, change) != belgrade_find(b, from, change, false) { return 9 }
                    }
                }
                ankara[start + at] = saved
            }
            for from in 0...count {
                if builtin.find_non_ascii(a, from) != count { return 10 }
                for needle in [u8(0x41), u8(0x47), u8(0), u8(0xFF)] {
                    if builtin.find_byte(a, from, needle) != belgrade_find(a, from, needle, false) { return 11 }
                }
            }
        }
    }
    return 67
}
)");
}

TEST_CASE("long byte ranges agree with byte loops", "[bytes][native]") {
    collection_test::execute(R"(
import core
import builtin
func main() -> Int {
    var izmir = core.buffer<u8>(capacity: 104)
    for i in 0..<104 { izmir.append(u8(truncating: (i * 37 + 11) % 7 + 0x41)) }
    var ankara = core.buffer<u8>(capacity: 104)
    for i in 0..<104 { ankara.append(izmir[i]) }
    let lengths = [47, 48, 49, 63, 64, 65, 72, 79, 80, 81, 96, 97, 101]
    for start in 0..<3 {
        for count in lengths {
            let a = builtin.slice_read<u8>(izmir.span(), start, count)
            if !builtin.bytes_equal(a, builtin.slice_read<u8>(ankara.span(), start, count)) { return 1 }
            if builtin.find_non_ascii(a, 0) != count || builtin.find_byte(a, 0, 0) != count { return 2 }
            for at in [0, 1, count / 2, count - 17, count - 9, count - 1] {
                let saved = ankara[start + at]
                ankara[start + at] = 0x80
                let b = builtin.slice_read<u8>(ankara.span(), start, count)
                if builtin.bytes_equal(a, b) { return 3 }
                if builtin.compare_bytes(a, b) != -1 || builtin.compare_bytes(b, a) != 1 { return 4 }
                if builtin.find_non_ascii(b, 0) != at || builtin.find_byte(b, 0, 0x80) != at { return 5 }
                if at > 0 && builtin.find_byte(b, at - 1, 0x80) != at { return 6 }
                if builtin.find_byte(b, at + 1, 0x80) != count { return 7 }
                ankara[start + at] = saved
            }
        }
    }
    return 67
}
)");
}

TEST_CASE("byte searches trap when they start outside their span", "[bytes][native]") {
    const std::string prelude =
        "import core\nimport builtin\nfunc at(_ n: Int) -> Int { return n }\n";
    concurrency_test::traps(prelude + "func main() -> Int { let a = [u8(1), 2, 3]; "
                                      "return builtin.find_byte(core.read_span(a), at(4), 1) }",
                            "byte search start out of bounds");
    concurrency_test::traps(prelude +
                                "func main() -> Int { let a = [u8(1), 2, 3]; "
                                "return builtin.find_non_ascii(core.read_span(a), at(0 - 1)) }",
                            "byte search start out of bounds");
    concurrency_test::traps(prelude +
                                "func main() -> Int { let a = [u8(1), 2, 3]; "
                                "return core.find_byte(core.read_span(a), 3, from: at(5)) ?? 0 }",
                            "byte search start out of bounds");
}

TEST_CASE("byte groups agree with byte loops everywhere", "[bytes][native]") {
    collection_test::execute(R"(
import core
import builtin
func expected(_ bytes: ReadSpan<u8>, _ at: Int, _ byte: u8, _ high: Bool) -> UInt {
    var bits: UInt = 0
    for i in 0..<16 {
        let value = bytes[at + i]
        if (high && value >= 0x80) || (!high && value == byte) { bits = bits | (UInt(1) << UInt(4 * i)) }
    }
    return bits
}
func main() -> Int {
    let classes = [u8(0), u8(0x41), u8(0x7F), u8(0x80), u8(0xFE), u8(0xFF), u8(7), u8(67)]
    var trabzon = core.buffer<u8>(capacity: 48)
    for i in 0..<48 { trabzon.append(classes[(i * 5 + i / 7) % 8]) }
    let bytes = trabzon.span()
    for at in 0...32 {
        if builtin.byte_group_high(bytes, at) != expected(bytes, at, 0, true) { return 1 }
        for needle in classes {
            if builtin.byte_group(bytes, at, needle) != expected(bytes, at, needle, false) { return 2 }
        }
    }
    return 67
}
)");
    const std::string prelude =
        "import core\nimport builtin\nfunc at(_ n: Int) -> Int { return n }\n";
    for (const char* call : {"builtin.byte_group(core.read_span(a), at(5), 1)",
                             "builtin.byte_group_high(core.read_span(a), at(0 - 1))"}) {
        CAPTURE(call);
        concurrency_test::traps(prelude + "func main() -> Int { let a = [u8(1); 20]; return Int(" +
                                    call + ") }",
                                "byte group out of bounds");
    }
}

#ifdef YUGO_HAS_LLVM
namespace {
std::string emitted(Compilation& c, OutputKind kind, unsigned optimization) {
    auto output = emit_llvm(c.module, c.sources, c.diagnostics, {kind, optimization, true});
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(output.success);
    return output.bytes;
}
}

TEST_CASE("byte helpers need no FP/SIMD and call nothing", "[bytes][codegen]") {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.target.triple = "arm64-none";
    auto c = compile({{"kotor.yugo", R"(import core
import raw
@export("C", name: "kotor_same")
func kotor_same(_ a: *u8, _ b: *u8, _ n: Int) -> Int {
    unsafe {
        let x = raw.read_span<u8>(a, count: n)
        let y = raw.read_span<u8>(b, count: n)
        if core.bytes_equal(x, y) { return core.compare_bytes(x, y) }
        return core.find_byte(x, 10) ?? -1
    }
}
@export("C", name: "yugo_env_trap")
unsafe func kotor_trap(_ site: *raw.TrapSite, _ a: u64, _ b: u64) -> Never { while true {} }
)"}},
                     options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        CAPTURE(optimization);
        auto assembly = emitted(*c, OutputKind::Assembly, optimization);
        CHECK(assembly.find("yugo_bytes_equal") != std::string::npos);
        for (auto vector : {"\tq0", " q0", "ldr\tq", "ld1", "cmeq", "umaxv", "v0.16b"}) {
            CAPTURE(vector);
            CHECK(assembly.find(vector) == std::string::npos);
        }
        auto object = emitted(*c, OutputKind::Object, optimization);
        CHECK(object_audit::undefined_symbols(object).empty());
    }
}

TEST_CASE("byte groups use SIMD when enabled and general registers otherwise",
          "[bytes][codegen]") {
    const std::string source = R"(import builtin
import raw
@export("C", name: "kotor_group")
func kotor_group(_ pointer: *u8, _ count: Int, _ at: Int) -> UInt {
    unsafe {
        let bytes = raw.read_span<u8>(pointer, count: count)
        return builtin.byte_group(bytes, at, 67) | builtin.byte_group_high(bytes, at)
    }
}
@export("C", name: "yugo_env_trap")
unsafe func kotor_trap(_ site: *raw.TrapSite, _ a: u64, _ b: u64) -> Never { while true {} }
)";
    CompileOptions bare;
    bare.load_module = collection_test::library;
    bare.target.triple = "arm64-none";
    auto c = compile({{"kotor.yugo", source}}, bare);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        CAPTURE(optimization);
        auto assembly = emitted(*c, OutputKind::Assembly, optimization);
        for (auto vector : {"\tq0", " q0", "ldr\tq", "cmeq", "shrn", "v0.16b"}) {
            CAPTURE(vector);
            CHECK(assembly.find(vector) == std::string::npos);
        }
    }
    auto hosted = collection_test::compile_source(source + "func main() -> Int { return 67 }\n",
                                                  true, Profile::Release);
    INFO(hosted->diagnostics.render_text(hosted->sources));
    REQUIRE(hosted->ok());
    auto assembly = emitted(*hosted, OutputKind::Assembly, 2);
    if (hosted->module.target.architecture == Architecture::X86_64) {
        CHECK(assembly.find("pcmpeqb") != std::string::npos);
        CHECK(assembly.find("psrlw") != std::string::npos);
        CHECK(assembly.find("packuswb") != std::string::npos);
    } else {
        CHECK(assembly.find("cmeq") != std::string::npos);
        CHECK(assembly.find("shrn") != std::string::npos);
    }
}

TEST_CASE("text equality and validation use the byte helpers", "[bytes][codegen]") {
    auto c = collection_test::compile_source(R"(
import core
import text
func ohrid(_ a: text.View, _ b: text.View) -> Bool { return text.equal(a, b) }
func struga(_ bytes: ReadSpan<u8>) -> Bool {
    switch text.validate(bytes) {
    case .ok(_): return true
    case .err(_): return false
    }
}
func main() -> Int {
    let a = text.literal("Ohrid")
    if ohrid(a, a) && struga(text.bytes(a)) { return 67 }
    return 0
}
)",
                                             true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto ir = emitted(*c, OutputKind::LLVM, 0);
    std::istringstream lines(ir);
    std::string line;
    int helpers = 0;
    while (std::getline(lines, line)) {
        if (line.starts_with("define internal") &&
            (line.find("@yugo_bytes_equal(") != std::string::npos ||
             line.find("@yugo_find_non_ascii(") != std::string::npos)) {
            ++helpers;
        }
    }
    CHECK(helpers == 2);
    CHECK(ir.find("memory(argmem: read)") != std::string::npos);
}
#endif
