#include "collection_support.h"
#include <catch2/catch_test_macros.hpp>
using namespace yugo;
namespace {
std::unique_ptr<Compilation> text_compile(std::string source, bool checking = true,
                                          Profile profile = Profile::Debug) {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.borrow_check = checking;
    options.profile = profile;
    return compile_for_host({{"text-test.yugo", std::move(source)}}, options);
}
void check_program(const std::string& source, uint64_t steps = 10000000) {
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            auto c = text_compile(source, checking, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            auto interpreted = mir::interpret(c->module, {}, steps);
            INFO(interpreted.error);
            INFO(c->sources.text(interpreted.trap_span));
            REQUIRE(interpreted.ok());
            CHECK(interpreted.result == 67);
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                TempDirectory dir;
                auto object = dir.path() / "text.o", binary = dir.path() / "text";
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
                auto run = run_process({binary.string()});
                INFO(run.err);
                CHECK(run.exit_code == 67);
                CHECK(run.out == interpreted.output);
            }
#endif
        }
    }
}
}
TEST_CASE("static bytes and UTF-8 ownership preserve content across execution modes",
          "[text][bytes]") {
    check_program(R"(
import text as utf8
import core
func exercise() -> Result<Int, utf8.Error> {
    let binary = b"\x00\xFF\x43"
    let raw = core.static_bytes(binary)
    assert(raw.count == 3 && raw[0] == 0 && raw[1] == 255 && raw[2] == 67)
    switch utf8.validate(raw) { case .ok(let text): assert(false); case .err(let e): assert(e.offset == 1) }
    switch core.slice_read<u8>(raw, start: 3, count: 0) { case .none: assert(false); case .some(let tail): assert(tail.count == 0) }
    switch core.slice_read<u8>(raw, start: -1, count: 1) { case .none: {}; case .some(let tail): assert(false) }
    var text = utf8.mutable_string(capacity: 0)?
    text.append_literal("café\0")?
    text.append_scalar('😀')?
    assert(utf8.scalar_count(text.view()) == 6)
    let replacement = "67"
    text.replace(range: utf8.ByteRange(start: 3, end: 5), with: utf8.literal(replacement))?
    let expected = "caf67\0😀"
    assert(utf8.equal(text.view(), utf8.literal(expected)))
    let shared = utf8.share(consume text)?
    let alias = shared
    var cursor = utf8.scalars(alias)
    var count = 0
    var finished = false
    while !finished { switch cursor.next() { case .none: finished = true; case .some(let scalar): count += 1 } }
    assert(count == 7)
    let allocator = core.system_allocator()
    var clone = utf8.copy(alias.view(), allocator: allocator)?
    clone.truncate(at: 3)?
    assert(clone.byte_count() == 3 && alias.byte_count() == 10)
    clone.clear()
    clone.append_format(-9223372036854775808)?
    assert(utf8.parse_integer<Int>(clone.view())? == -9223372036854775808)
    clone.clear()
    let largest: UInt = 18446744073709551615
    clone.append_format(largest)?
    assert(utf8.parse_integer<UInt>(clone.view())? == 18446744073709551615)
    let overflow = "18446744073709551616"
    switch utf8.parse_integer<UInt>(utf8.literal(overflow)) { case .ok(let n): assert(false); case .err(let e): assert(e.offset == 19) }
    let pattern = "67"
    switch utf8.find(alias.view(), utf8.literal(pattern), from: 0, allocator: allocator)? {
    case .none: assert(false)
    case .some(let range): assert(range.start == 3 && range.end == 5)
    }
    return .ok(67)
}
func main() -> Int { switch exercise() { case .ok(let n): return n; case .err(let error): print(error.offset); return 1 } }
)");
}
TEST_CASE("byte literals reject malformed escapes and text views keep loans",
          "[text][diagnostics]") {
    for (auto source : {R"(func main() { let x = b"\xF" })", R"(func main() { let x = b"é" })",
                        R"(func main() { let x = "\xFF" })"}) {
        auto c = text_compile(source);
        CHECK_FALSE(c->ok());
        CHECK(c->diagnostics.render_text(c->sources).find("E0104") != std::string::npos);
    }
    std::string source = R"(
import text as utf8
func f(_ s: inout utf8.MutableString) {
    let view = s.view()
    s.clear()
    print(utf8.byte_count(view))
}
)";
    CHECK_FALSE(text_compile(source)->ok());
    CHECK(text_compile(source, false)->ok());
}

TEST_CASE("Yugo Unicode algorithms handle canonical equivalence and grapheme state",
          "[text][unicode]") {
    check_program(R"(
import text as utf8
import core
import unicode
func run() -> Result<Int, utf8.Error> {
    let allocator = core.system_allocator()
    let a = "é"
    let b = "é"
    assert(!utf8.equal(utf8.literal(a), utf8.literal(b)))
    assert(unicode.equal_canonical(utf8.literal(a), utf8.literal(b), max_bytes: 67, allocator: allocator)?)
    let word = "Straße"
    let upper = "STRASSE"
    assert(unicode.equal_caseless(utf8.literal(word), utf8.literal(upper), max_bytes: 67, allocator: allocator)?)
    let emoji = "👩‍👩‍👧‍👦🇹🇷é"
    assert(unicode.grapheme_count(utf8.literal(emoji)) == 3)
    let string = utf8.string(emoji)?
    var iterator = unicode.graphemes(string)
    var count = 0
    var finished = false
    while !finished { switch iterator.next() { case .none: finished = true; case .some(let view): count += 1 } }
    assert(count == 3)
    let hangul = "각"
    let composed = unicode.normalize(utf8.literal(hangul), form: .nfc, max_bytes: 3, allocator: allocator)?
    let expected = "각"
    assert(utf8.equal(composed.view(), utf8.literal(expected)))
    switch unicode.normalize(utf8.literal(hangul), form: .nfd, max_bytes: 3, allocator: allocator) {
    case .ok(let value): assert(false)
    case .err(let e): switch e.kind { case .limit: {}; default: assert(false) }
    }
    return .ok(67)
}
func main() -> Int { switch run() { case .ok(let value): return value; case .err(let e): print(e.offset); return 1 } }
)",
                  30000000);
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("full pinned Unicode conformance corpus", "[text][unicode][conformance]") {
    std::vector<SourceInput> inputs;
    std::string error;
    for (auto name : {"conformance.yugo", "corpus.yugo"}) {
        auto path = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "tests/unicode" / name;
        auto source = read_file(path, error);
        REQUIRE(source);
        inputs.push_back({path.string(), *source});
    }
    CompileOptions options;
    options.load_module = collection_test::library;
    auto c = compile_for_host(std::move(inputs), options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto emitted = emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::Object, 2, true});
    REQUIRE(emitted.success);
    TempDirectory directory;
    auto object = directory.path() / "conformance.o", binary = directory.path() / "conformance";
    REQUIRE(write_file(object, emitted.bytes, error));
    auto link =
        run_process({"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
    INFO(link.err);
    REQUIRE(link.ok());
    auto result = run_process({binary.string()}, 120);
    INFO(result.out);
    INFO(result.err);
    CHECK(result.ok());
    CHECK(result.out.empty());
}
#endif

TEST_CASE("safe memory streams preserve read ahead and bounded line semantics", "[text][io]") {
    check_program(R"(
import io
import core
import text as utf8
func run() -> Result<Int, io.Error> {
    let allocator = core.system_allocator()
    let literal = b"abc\r\n\nlast"
    var input = core.buffer<u8>(capacity: 0)
    assert(core.try_append_span<u8>(&input, core.static_bytes(literal)))
    let array = core.freeze<u8>(consume input)
    var reader = io.buffered_reader<io.MemoryReader>(io.memory_reader(array), capacity: 2, allocator: allocator)?
    switch reader.read_line(max_bytes: 5, allocator: allocator)? {
    case .none: assert(false)
    case .some(let text): let expected = "abc"; assert(utf8.equal(text.view(), utf8.literal(expected)))
    }
    switch reader.read_line(max_bytes: 1, allocator: allocator)? { case .none: assert(false); case .some(let text): assert(text.byte_count() == 0) }
    switch reader.read_all(max_bytes: 2, allocator: allocator) {
    case .ok(let data): assert(false)
    case .err(let error): switch error.kind { case .limit: assert(error.transferred == 2); default: assert(false) }
    }
    switch reader.peek()? { case .none: assert(false); case .some(let byte): assert(byte == 115) }
    switch reader.read_line(max_bytes: 2, allocator: allocator)? {
    case .none: assert(false)
    case .some(let text): let expected = "st"; assert(utf8.equal(text.view(), utf8.literal(expected)))
    }
    switch reader.read_line(max_bytes: 0, allocator: allocator)? { case .none: {}; case .some(let text): assert(false) }
    let memory = io.memory_writer(capacity: 0, allocator: allocator)?
    var writer = io.buffered_writer<io.MemoryWriter>(consume memory, capacity: 3, allocator: allocator)?
    io.write(&writer, -9223372036854775808)?
    io.write_literal<io.BufferedWriter<io.MemoryWriter>>(&writer, "\n")?
    writer.flush()?
    assert(writer.pending_bytes() == 0)
    let underlying = writer.underlying()
    let written = underlying.pointee.bytes()
    assert(written.count == 21 && written[0] == 45 && written[20] == 10)
    return .ok(67)
}
func main() -> Int { switch run() { case .ok(let n): return n; case .err(let e): print(io.message(e)); return 1 } }
)");
}

TEST_CASE("text allocation failure and malformed UTF-8 retain explicit ownership",
          "[text][ownership]") {
    check_program(R"(
import text as utf8
import core
func invalid(_ input: StaticBytes, _ offset: Int) {
    switch utf8.validate(core.static_bytes(input)) {
    case .ok(let value): assert(false)
    case .err(let error): assert(error.offset == offset)
    }
}
func run() -> Result<Int, utf8.Error> {
    invalid(b"\x80", 0); invalid(b"\xC0\x80", 0); invalid(b"\xC2", 0)
    invalid(b"\xE0\x80\x80", 0); invalid(b"\xED\xA0\x80", 0)
    invalid(b"\xF0\x80\x80\x80", 0); invalid(b"\xF4\x90\x80\x80", 0)
    invalid(b"\xF5\x80\x80\x80", 0); invalid(b"\xE2A\x80", 1)
    let extremes = b"\x00\x7F\xC2\x80\xDF\xBF\xE0\xA0\x80\xEF\xBF\xBF\xF0\x90\x80\x80\xF4\x8F\xBF\xBF"
    let valid = utf8.validate(core.static_bytes(extremes))?
    assert(utf8.scalar_count(valid) == 8)
    // Exactly the Storage header and eight bytes: freezing has no space for its owner.
    let arena = core.arena(capacity: 40)
    {
        let allocator = core.arena_allocator(arena)
        var string = utf8.make_mutable(capacity: 8, allocator: allocator)?
        string.append_literal("67")?
        switch string.reserve(capacity: 4096) { case .ok(let unit): assert(false); case .err(let error): {} }
        let expected = "67"
        assert(utf8.equal(string.view(), utf8.literal(expected)))
        switch utf8.freeze(consume string) {
        case .ok(let result): assert(false)
        case .err(let original): assert(utf8.equal(original.view(), utf8.literal(expected)))
        }
    }
    assert(core.reset_arena(arena))
    var binary = core.buffer<u8>(capacity: 2)
    binary.append(255)
    switch utf8.from_buffer(consume binary) {
    case .ok(let string): assert(false)
    case .err(let failure):
        let (error, original) = consume failure
        var recovered = consume original
        recovered.append(67)
        assert(recovered.count() == 2 && error.offset == 0)
    }
    return .ok(67)
}
func main() -> Int { switch run() { case .ok(let n): return n; case .err(let e): return 1 } }
)");
}

TEST_CASE("buffered writers preserve unwritten suffixes and report partial progress",
          "[text][io]") {
    check_program(R"(
import io
import core
import builtin
struct ShortWriter: io.Writer {
    var output: io.MemoryWriter
    var remaining: Int
    mutating func write(_ source: ReadSpan<u8>) -> Result<Int, io.Error> {
        if self.remaining == 0 { return .err(io.Error(kind: .os, native_code: 67, transferred: 0, offset: 0)) }
        var count = source.count
        if count > self.remaining { count = self.remaining }
        if count > 2 { count = 2 }
        let result = self.output.write(builtin.slice_read<u8>(source, 0, count))?
        self.remaining -= result
        return .ok(result)
    }
    mutating func flush() -> Result<(), io.Error> { return .ok(()) }
}
struct Stalled: io.Writer {
    mutating func write(_ source: ReadSpan<u8>) -> Result<Int, io.Error> { return .ok(0) }
    mutating func flush() -> Result<(), io.Error> { return .ok(()) }
}
func run() -> Result<Int, io.Error> {
    let allocator = core.system_allocator()
    let input = b"abcdef"
    var short = ShortWriter(output: io.memory_writer(capacity: 8, allocator: allocator)?, remaining: 3)
    switch io.write_all<ShortWriter>(&short, core.static_bytes(input)) {
    case .ok(let unit): assert(false)
    case .err(let error): assert(error.transferred == 3 && error.native_code == 67)
    }
    var writer = io.buffered_writer<ShortWriter>(consume short, capacity: 6, allocator: allocator)?
    io.write_all<io.BufferedWriter<ShortWriter>>(&writer, core.static_bytes(input))?
    { let inner = writer.underlying(); inner.pointee.remaining = 2 }
    switch writer.flush() { case .ok(let unit): assert(false); case .err(let error): assert(error.transferred == 2) }
    assert(writer.pending_bytes() == 4)
    { let inner = writer.underlying(); inner.pointee.remaining = 67 }
    writer.flush()?
    {
        let inner = writer.underlying()
        let data = inner.pointee.output.bytes()
        let expected = b"abcabcdef"
        let wanted = core.static_bytes(expected)
        assert(data.count == wanted.count)
        for i in 0..<data.count { assert(data[i] == wanted[i]) }
    }
    var stalled = Stalled()
    switch io.write_all<Stalled>(&stalled, core.static_bytes(input)) {
    case .ok(let unit): assert(false)
    case .err(let error): switch error.kind { case .no_progress: assert(error.transferred == 0); default: assert(false) }
    }
    return .ok(67)
}
func main() -> Int { switch run() { case .ok(let n): return n; case .err(let e): return 1 } }
)");
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("safe file handles distinguish binary input UTF-8 errors and closed handles",
          "[text][io][native]") {
    TempDirectory directory;
    auto path = directory.path() / "file with spaces.bin";
    std::string source = R"(
import io
import core
import system
import text as utf8
func run() -> Result<Int, io.Error> uses system.Files {
    let allocator = core.system_allocator()
    let path = PATH
    let input = b"\xFF\x00\x43"
    var file = io.open(utf8.literal(path), mode: .create_new, allocator: allocator)?
    io.write_all<io.File>(&file, core.static_bytes(input))?
    file.close()?
    switch file.close() { case .ok(let unit): assert(false); case .err(let error): switch error.kind { case .closed: {}; default: assert(false) } }
    switch io.open(utf8.literal(path), mode: .create_new, allocator: allocator) { case .ok(let other): assert(false); case .err(let error): assert(error.native_code > 0) }
    let read = io.read_file(utf8.literal(path), max_bytes: 3, allocator: allocator)?
    let bytes = read.span()
    assert(bytes.count == 3 && bytes[0] == 255 && bytes[2] == 67)
    switch io.read_text_file(utf8.literal(path), max_bytes: 3, allocator: allocator) {
    case .ok(let text): assert(false)
    case .err(let error): switch error.kind { case .invalid_utf8: assert(error.offset == 0); default: assert(false) }
    }
    let bad = "bad\0path"
    switch io.open(utf8.literal(bad), mode: .read, allocator: allocator) { case .ok(let other): assert(false); case .err(let error): switch error.kind { case .invalid_path: {}; default: assert(false) } }
    let text = "café\n"
    io.write_file(utf8.literal(path), core.string_bytes(text), mode: .truncate, allocator: allocator)?
    io.write_file(utf8.literal(path), core.string_bytes(text), mode: .append, allocator: allocator)?
    let result = io.read_text_file(utf8.literal(path), max_bytes: 12, allocator: allocator)?
    let expected = "café\ncafé\n"
    assert(utf8.equal(result.view(), utf8.literal(expected)))
    return .ok(67)
}
func main() -> Int { switch run() { case .ok(let n): return n; case .err(let e): print(io.message(e)); print(e.native_code); return 1 } }
)";
    source.replace(source.find("PATH"), 4, json_quote(path.string()));
    for (bool checking : {true, false}) {
        auto c = text_compile(source, checking);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        for (unsigned optimization : {0u, 2u}) {
            std::error_code ec;
            std::filesystem::remove(path, ec);
            auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                     {OutputKind::Object, optimization, true});
            REQUIRE(emitted.success);
            auto object = directory.path() / "files.o", binary = directory.path() / "files";
            std::string error;
            REQUIRE(write_file(object, emitted.bytes, error));
            auto link = run_process(
                {"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
            INFO(link.err);
            REQUIRE(link.ok());
            auto result = run_process({binary.string()});
            INFO(result.out);
            INFO(result.err);
            CHECK(result.exit_code == 67);
        }
    }
}
#endif

TEST_CASE("static byte and slice MIR contracts cannot be forged", "[text][mir]") {
    auto c = text_compile(R"(
import core
func main() -> Int {
    let data = b"abc"
    switch core.slice_read<u8>(core.static_bytes(data), start: 1, count: 1) {
    case .none: return 0
    case .some(let bytes): return Int(bytes[0])
    }
}
)");
    REQUIRE(c->ok());
    bool changed = false;
    for (auto& function : c->module.functions) {
        for (auto& block : function.blocks) {
            for (auto& in : block.instructions) {
                if (in.op == mir::Op::Raw && in.raw == cfg::RawOp::SliceRead) {
                    in.element_type = {mir::builtin(mir::Builtin::F64).value};
                    changed = true;
                }
            }
        }
    }
    REQUIRE(changed);
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(c->module, diagnostics));
}

TEST_CASE("StaticString MIR preserves the text literal UTF-8 invariant", "[text][mir]") {
    auto c = text_compile("func main() { print(\"valid\") }");
    REQUIRE(c->ok());
    for (auto& function : c->module.functions) {
        for (auto& block : function.blocks) {
            for (auto& in : block.instructions) {
                if (in.op == mir::Op::Constant &&
                    function.locals[in.result.value].type == mir::builtin(mir::Builtin::String)) {
                    in.text = std::string(1, static_cast<char>(255));
                }
            }
        }
    }
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(c->module, diagnostics));
}

TEST_CASE("Char bridges validated text scalars and raw storage", "[char][text]") {
    check_program(R"(
import core
import text as utf8
import raw
func exercise() -> Result<Int, utf8.Error> {
    assert(raw.size_of<Char>() == 4 && raw.alignment_of<Char>() == 4 && raw.stride_of<Char>() == 4)
    let accepted: [u32; 8] = [0, 67, 0xD7FF, 0xE000, 0xFDD0, 0x378, 0x1F600, 0x10FFFF]
    var text = utf8.mutable_string(capacity: 0)?
    for i in 0..<8 {
        switch core.char_from_u32(accepted[i]) {
        case .none: assert(false)
        case .some(let c): assert(u32(c) == accepted[i]); text.append_scalar(c)?
        }
    }
    let invalid: [u32; 4] = [0xD800, 0xDFFF, 0x110000, 0xFFFFFFFF]
    for i in 0..<4 { switch core.char_from_u32(invalid[i]) { case .none: {}; case .some(let c): assert(false) } }
    assert(utf8.scalar_count(text.view()) == 8)
    let shared = utf8.share(consume text)?
    var iterator = utf8.scalars(shared)
    var offset = 0
    for i in 0..<8 {
        let step = utf8.scalar_at(shared.view(), at: offset)?
        let c: Char = step.value
        assert(c == Char(accepted[i]))
        switch iterator.next() { case .none: assert(false); case .some(let next): assert(next == c) }
        offset = step.next
    }
    switch iterator.next() { case .none: {}; case .some(let c): assert(false) }
    assert(offset == shared.byte_count())
    let string = "é😀"
    let view = utf8.literal(string)
    assert(utf8.scalar_at(view, at: 0)?.value == 'é')
    assert(utf8.scalar_at(view, at: 2)?.value == '😀')
    switch utf8.scalar_at(view, at: 1) { case .ok(let value): assert(false); case .err(let e): {} }
    let values: [Char; 3] = ['C', 'é', '😀']
    let span = core.read_span<Char, 3>(values)
    assert(span[2] == '😀')
    var buffer = core.buffer<Char>(capacity: 0)
    assert(core.try_append_span<Char>(&buffer, span))
    let array = core.freeze<Char>(consume buffer)
    assert(array.span()[1] == 'é')
    unsafe {
        var slot = raw.zeroed<Char>()
        let zero = raw.assume_init<Char>(consume slot)
        assert(zero == '\0')
        var uninit = raw.uninit<Char>()
        raw.initialize<Char>(raw.uninit_pointer<Char>(&uninit), to: '😀')
        var c = raw.assume_init<Char>(consume uninit)
        let pointer = &c
        assert(raw.read_copy<Char>(raw.as_const<Char>(pointer)) == '😀')
        raw.write_unaligned<Char>(pointer, value: 'é')
        assert(raw.read_unaligned<Char>(raw.as_const<Char>(pointer)) == 'é')
    }
    return .ok(67)
}
func main() -> Int { switch exercise() { case .ok(let value): return value; case .err(let e): return 1 } }
)");
}

TEST_CASE("interpreter rejects invalid Char bytes read through unsafe storage",
          "[char][text][mir]") {
    auto c = text_compile(R"(
import raw
func main() {
    unsafe {
        var scalar: u32 = 0xD800
        let pointer = raw.cast<u32, Char>(&scalar)
        print(raw.read_copy<Char>(raw.as_const<Char>(pointer)))
    }
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    CHECK_FALSE(result.ok());
    CHECK(result.error.find("invalid Char representation") != std::string::npos);
}

TEST_CASE("Yugoslav republic flags round trip through pairs of Chars",
          "[char][text][unicode][flags]") {
    check_program(R"(
import core
import text as utf8
import unicode
func exercise() -> Result<Int, utf8.Error> {
    // Slovenia, Croatia, Bosnia and Herzegovina, Serbia, Montenegro, Macedonia.
    // A flag is two regional-indicator scalars, not a single Char.
    let flags: [StaticString; 6] = ["🇸🇮", "🇭🇷", "🇧🇦", "🇷🇸", "🇲🇪", "🇲🇰"]
    let letters: [Char; 12] = [
        '🇸', '🇮',
        '🇭', '🇷',
        '🇧', '🇦',
        '🇷', '🇸',
        '🇲', '🇪',
        '🇲', '🇰'
    ]
    var text = utf8.mutable_string(capacity: 0)?
    for i in 0..<6 {
        let expected = flags[i]
        let flag = utf8.literal(expected)
        assert(utf8.byte_count(flag) == 8)
        assert(utf8.scalar_count(flag) == 2)
        assert(unicode.grapheme_count(flag) == 1)
        let first = utf8.scalar_at(flag, at: 0)?
        let second = utf8.scalar_at(flag, at: first.next)?
        assert(first.value == letters[i * 2] && first.next == 4)
        assert(second.value == letters[i * 2 + 1] && second.next == 8)
        text.append_scalar(letters[i * 2])?
        text.append_scalar(letters[i * 2 + 1])?
        assert(unicode.grapheme_count(text.view()) == i + 1)
    }
    let expected = "🇸🇮🇭🇷🇧🇦🇷🇸🇲🇪🇲🇰"
    assert(utf8.equal(text.view(), utf8.literal(expected)))
    assert(utf8.byte_count(text.view()) == 48)
    assert(utf8.scalar_count(text.view()) == 12)
    assert(unicode.grapheme_count(text.view()) == 6)
    let shared = utf8.share(consume text)?
    var scalars = utf8.scalars(shared)
    for i in 0..<12 {
        switch scalars.next() {
        case .none: assert(false)
        case .some(let scalar): assert(scalar == letters[i])
        }
    }
    switch scalars.next() { case .none: {}; case .some(let scalar): assert(false) }
    var graphemes = unicode.graphemes(shared)
    for i in 0..<6 {
        let expectedFlag = flags[i]
        switch graphemes.next() {
        case .none: assert(false)
        case .some(let flag): assert(utf8.equal(flag, utf8.literal(expectedFlag)))
        }
    }
    switch graphemes.next() { case .none: {}; case .some(let flag): assert(false) }
    return .ok(67)
}
func main() -> Int { switch exercise() { case .ok(let value): return value; case .err(let e): return 1 } }
)");
    for (auto flag : {"🇸🇮", "🇭🇷", "🇧🇦", "🇷🇸", "🇲🇪", "🇲🇰"}) {
        const auto literal = "'" + std::string(flag) + "'";
        auto c = text_compile("func invalid() { let flag: Char = " + literal + " }");
        REQUIRE_FALSE(c->ok());
        REQUIRE(!c->diagnostics.all().empty());
        CHECK(c->diagnostics.all()[0].code == "E0108");
        CHECK(c->sources.text(c->diagnostics.all()[0].span) == literal);
    }
}

TEST_CASE("Writer defaults and forwarding APIs share static dispatch and formatting",
          "[io][protocols]") {
    check_program(R"(
import core
import io
import text as utf8
struct Override: io.Writer {
    var calls: Int
    mutating func write(_ source: ReadSpan<u8>) -> Result<Int, io.Error> { return .ok(source.count) }
    mutating func flush() -> Result<(), io.Error> { return .ok(()) }
    mutating func write_literal(_ value: StaticString) -> Result<(), io.Error> {
        self.calls += 1
        return .ok(())
    }
}
func run() -> Result<Int, io.Error> {
    let allocator = core.system_allocator()
    var writer = io.memory_writer(capacity: 32, allocator: allocator)?
    writer.write_literal("value=")?
    io.write(&writer, -67)?
    writer.write_literal("/")?
    io.write(&writer, UInt(67))?
    let slash = "/"
    writer.write_text(utf8.literal(slash))?
    writer.write_bool(true)?
    let bang = "!"
    writer.write_all(core.string_bytes(bang))?
    io.write_literal(&writer, "?")?
    let expected = "value=-67/67/true!?"
    let wanted = core.string_bytes(expected)
    let actual = writer.bytes()
    assert(actual.count == wanted.count)
    for i in 0..<wanted.count { assert(actual[i] == wanted[i]) }
    var custom = Override(calls: 0)
    custom.write_literal("direct")?
    io.write_literal(&custom, "forwarded")?
    custom.write_bool(true)?
    assert(custom.calls == 3)
    return .ok(67)
}
func main() -> Int {
    switch run() { case .ok(let n): return n; case .err(let error): return 1 }
}
)");
}
