#include "collection_support.h"
#include "hosted_compile.h"
#include "yugo/frontend.h"
#include "yugo/support.h"
#include "yugo/verify.h"
#include <catch2/catch_test_macros.hpp>

namespace {
yugo::CompileOptions ankara_options() {
    yugo::CompileOptions balkan_options;
    balkan_options.load_module = yugo::collection_test::library;
    return balkan_options;
}
[[maybe_unused]] std::unique_ptr<yugo::Compilation>
ankara_compile(const std::string& balkan_source) {
    return yugo::compile_for_host({{"ankara.yugo", balkan_source}}, ankara_options());
}
[[maybe_unused]] const yugo::FunctionVerification&
function_named(const yugo::VerificationReport& report, std::string_view balkan_name) {
    for (const auto& balkan_function : report.functions) {
        if (balkan_function.name == balkan_name) {
            return balkan_function;
        }
    }
    FAIL("no verification result for " << balkan_name);
    throw std::logic_error("unreachable");
}
#ifdef YUGO_TEST_Z3
yugo::VerificationOptions izmir_options(const std::string& balkan_source, unsigned balkan_runs) {
    yugo::VerificationOptions balkan_options;
    balkan_options.solver = YUGO_TEST_Z3;
    balkan_options.runs.count = balkan_runs;
    balkan_options.recompile = [balkan_source](const yugo::SourceInput& balkan_driver) {
        return yugo::compile_for_host({{"ankara.yugo", balkan_source}, balkan_driver},
                                      ankara_options());
    };
    return balkan_options;
}
#endif
}

#ifdef YUGO_TEST_Z3
TEST_CASE("loops forget what they write in aggregates that hold views",
          "[verification][text][soundness]") {
    const std::string ankara = R"(
scoped struct Lexer {
    let input: ReadSpan<Int>
    var pos: Int
}
scoped struct Reader {
    var lexer: Lexer
    var hits: Int
}
@verify
func plovdiv(_ balkan_values: ReadSpan<Int>) -> Int
    ensures result == 0
{
    var balkan_lexer = Lexer(input: balkan_values, pos: 0)
    while balkan_lexer.pos < balkan_values.count
        decreases MathInt(balkan_values.count) - MathInt(balkan_lexer.pos)
    { balkan_lexer.pos += 1 }
    return balkan_lexer.pos
}
@verify
func sofia(_ balkan_values: ReadSpan<Int>) -> Int
    ensures result == balkan_values.count
{
    var balkan_lexer = Lexer(input: balkan_values, pos: 0)
    while balkan_lexer.pos < balkan_values.count
        invariant 0 <= balkan_lexer.pos && balkan_lexer.pos <= balkan_values.count
        decreases MathInt(balkan_values.count) - MathInt(balkan_lexer.pos)
    { balkan_lexer.pos += 1 }
    return balkan_lexer.pos
}
@verify
func varna(_ balkan_values: ReadSpan<Int>) -> Int
    ensures result == 0
{
    var balkan_reader = Reader(lexer: Lexer(input: balkan_values, pos: 0), hits: 0)
    while balkan_reader.lexer.pos < balkan_values.count
        invariant 0 <= balkan_reader.lexer.pos
        decreases MathInt(balkan_values.count) - MathInt(balkan_reader.lexer.pos)
    {
        balkan_reader.lexer.pos += 1
        balkan_reader.hits += 1
    }
    return balkan_reader.hits
}
@verify
func burgas(_ balkan_values: ReadSpan<Int>) -> Int
    requires balkan_values.count > 0
    ensures result == 67
{
    var balkan_lexer = Lexer(input: balkan_values, pos: 0)
    var balkan_seen = 67
    while balkan_lexer.pos < balkan_values.count
        decreases MathInt(balkan_values.count) - MathInt(balkan_lexer.pos)
    {
        balkan_seen = balkan_lexer.input[balkan_lexer.pos]
        balkan_lexer.pos += 1
    }
    return balkan_seen
}
)";
    auto balkan_compilation = ankara_compile(ankara);
    INFO(balkan_compilation->diagnostics.render_text(balkan_compilation->sources));
    REQUIRE(balkan_compilation->ok());
    const auto& balkan_report = yugo::verify(*balkan_compilation, izmir_options(ankara, 16));
    INFO(yugo::verification_json(balkan_report, balkan_compilation->sources));
    for (auto balkan_name : {"Main.plovdiv", "Main.varna", "Main.burgas"}) {
        INFO(balkan_name);
        const auto& balkan_function = function_named(balkan_report, balkan_name);
        CHECK(balkan_function.status == yugo::VerificationStatus::Unproven);
        bool balkan_confirmed = false;
        for (const auto& balkan_obligation : balkan_function.obligations) {
            balkan_confirmed |=
                balkan_obligation.execution && balkan_obligation.execution->status == "confirmed";
        }
        CHECK(balkan_confirmed);
    }
    const auto& balkan_sofia = function_named(balkan_report, "Main.sofia");
    CHECK(balkan_sofia.status == yugo::VerificationStatus::Proved);
    CHECK(balkan_sofia.runs.passed > 0);
    CHECK(balkan_sofia.runs.failed == 0);
    CHECK(balkan_report.error_code == "E0402");
}
#endif

#ifdef YUGO_TEST_Z3
namespace {
const yugo::VerificationReport& kotor_verify(std::unique_ptr<yugo::Compilation>& balkan_out,
                                             const std::string& balkan_source) {
    balkan_out = ankara_compile(balkan_source);
    INFO(balkan_out->diagnostics.render_text(balkan_out->sources));
    REQUIRE(balkan_out->ok());
    return yugo::verify(*balkan_out, izmir_options(balkan_source, 16));
}
void proved_and_runs(const yugo::VerificationReport& balkan_report, std::string_view balkan_name,
                     bool balkan_runnable = true) {
    INFO(balkan_name);
    const auto& balkan_function = function_named(balkan_report, balkan_name);
    CHECK(balkan_function.status == yugo::VerificationStatus::Proved);
    if (balkan_runnable) {
        CHECK(balkan_function.runs.untestable.empty());
        CHECK(balkan_function.runs.passed > 0);
    }
    CHECK(balkan_function.runs.failed == 0);
}
std::string replay_of(const yugo::VerificationReport& balkan_report, std::string_view balkan_name) {
    for (const auto& balkan_obligation : function_named(balkan_report, balkan_name).obligations) {
        if (balkan_obligation.execution &&
            balkan_obligation.status != yugo::VerificationStatus::Proved) {
            return balkan_obligation.execution->status + " " +
                   balkan_obligation.execution->execution.call;
        }
    }
    return "";
}
}

TEST_CASE("Char is a Unicode scalar value", "[verification][text]") {
    std::unique_ptr<yugo::Compilation> balkan_compilation;
    const auto& balkan_report = kotor_verify(balkan_compilation, R"(
@verify
func plovdiv(_ balkan_byte: u8) -> UInt
    ensures balkan_byte == b'n' ==> result == 10
    ensures balkan_byte != b'n' ==> result == UInt('\t')
{
    if balkan_byte == b'n' { return UInt('\n') }
    return UInt('\t')
}
@verify
func sofia(_ balkan_scalar: UInt) -> Char
    requires balkan_scalar <= 0x10FFFF && (balkan_scalar < 0xD800 || balkan_scalar > 0xDFFF)
    ensures UInt(result) == balkan_scalar
{ return Char(balkan_scalar) }
@verify
func varna(_ balkan_scalar: UInt) -> Char
    requires balkan_scalar <= 0x10FFFF
{ return Char(balkan_scalar) }
@verify
func burgas(_ balkan_char: Char) -> u8
    requires balkan_char < '\u{80}'
{ return u8(UInt(balkan_char)) }
@verify
func ruse(_ balkan_char: Char) -> u8 { return u8(UInt(balkan_char)) }
)");
    INFO(yugo::verification_json(balkan_report, balkan_compilation->sources));
    proved_and_runs(balkan_report, "Main.plovdiv");
    proved_and_runs(balkan_report, "Main.sofia");
    proved_and_runs(balkan_report, "Main.burgas");
    CHECK(replay_of(balkan_report, "Main.varna").starts_with("confirmed varna(55"));
    CHECK(function_named(balkan_report, "Main.ruse").status == yugo::VerificationStatus::Unproven);
    CHECK(replay_of(balkan_report, "Main.ruse").starts_with("confirmed ruse(Char(UInt("));
}

TEST_CASE("derived equality compares structurally", "[verification][text]") {
    std::unique_ptr<yugo::Compilation> balkan_compilation;
    const auto& balkan_report = kotor_verify(balkan_compilation, R"(import core
enum Kind: core.Equatable { case null; case array; case object }
struct Range: core.Equatable { var start: Int; var end: Int }
enum Code: core.Equatable { case none; case at(Range) }
struct Odd: core.Equatable {
    var value: Int
    func equals(_ other: borrowing Self) -> Bool { return self.value % 2 == other.value % 2 }
}
@verify
func plovdiv(_ balkan_kind: Kind, _ balkan_range: Range) -> Bool
    ensures result == (balkan_kind == .array && (balkan_range.start != 0 || balkan_range.end != 67))
{ return balkan_kind == .array && balkan_range != Range(start: 0, end: 67) }
@verify
func sofia(_ balkan_code: Code) -> Bool
    ensures result ==> balkan_code != .none
{ return balkan_code == .at(Range(start: 1, end: 2)) }
@verify
func varna(_ balkan_a: [Int; 3], _ balkan_b: [Int; 3]) -> Bool
    ensures result ==> balkan_a[0] == balkan_b[0]
{ return balkan_a == balkan_b }
@verify
func burgas(_ balkan_a: Odd, _ balkan_b: Odd) -> Bool { return balkan_a == balkan_b }
@verify
func kotor(_ balkan_kind: Kind) -> Bool
    ensures result
{ return balkan_kind == .null }
)");
    INFO(yugo::verification_json(balkan_report, balkan_compilation->sources));
    proved_and_runs(balkan_report, "Main.plovdiv");
    proved_and_runs(balkan_report, "Main.sofia");
    proved_and_runs(balkan_report, "Main.varna");
    CHECK(function_named(balkan_report, "Main.burgas").status ==
          yugo::VerificationStatus::Unsupported);
    CHECK(replay_of(balkan_report, "Main.kotor").starts_with("confirmed kotor(."));
}

TEST_CASE("static strings, string_bytes and span slices", "[verification][text]") {
    std::unique_ptr<yugo::Compilation> balkan_compilation;
    const auto& balkan_report = kotor_verify(balkan_compilation, R"(import core
@verify
func plovdiv(_ balkan_input: ReadSpan<u8>, _ balkan_cursor: inout Int, _ balkan_spelling: StaticString) -> Bool
    requires 0 <= balkan_cursor && balkan_cursor <= balkan_input.count
    modifies balkan_cursor
    ensures old(balkan_cursor) <= balkan_cursor && balkan_cursor <= balkan_input.count
    ensures result ==> MathInt(balkan_cursor) == MathInt(old(balkan_cursor)) + balkan_spelling.count
    ensures result ==> forall (balkan_i: MathInt) { 0 <= balkan_i && balkan_i < balkan_spelling.count ==> balkan_input[MathInt(old(balkan_cursor)) + balkan_i] == balkan_spelling[balkan_i] }
{
    let balkan_bytes = core.string_bytes(balkan_spelling)
    ghost let balkan_start: MathInt = MathInt(balkan_cursor)
    var balkan_i = 0
    while balkan_i < balkan_bytes.count
        invariant 0 <= balkan_i && balkan_i <= balkan_bytes.count
        invariant MathInt(balkan_bytes.count) == balkan_spelling.count
        invariant balkan_start <= MathInt(balkan_cursor) && balkan_cursor <= balkan_input.count
        invariant MathInt(balkan_cursor) == balkan_start + MathInt(balkan_i)
        invariant forall (balkan_k: MathInt) { 0 <= balkan_k && balkan_k < MathInt(balkan_i) ==> balkan_input[balkan_start + balkan_k] == balkan_spelling[balkan_k] }
        decreases MathInt(balkan_bytes.count) - MathInt(balkan_i)
    {
        if balkan_cursor >= balkan_input.count || balkan_input[balkan_cursor] != balkan_bytes[balkan_i] {
            return false
        }
        balkan_cursor += 1
        balkan_i += 1
    }
    return true
}
@verify
func sofia() -> Int
    ensures result == 4
{ return core.string_bytes("true").count }
@verify
func varna(_ balkan_values: ReadSpan<u8>, _ balkan_start: Int) -> Int
    requires 0 <= balkan_start && balkan_start <= balkan_values.count
    ensures result == balkan_values.count - balkan_start
{ return balkan_values[balkan_start...].count }
@verify
func burgas(_ balkan_values: ReadSpan<u8>) -> u8
    requires balkan_values.count >= 3
    ensures result == balkan_values[2]
{
    let balkan_middle = balkan_values[1..<3]
    return balkan_middle[1]
}
@verify
func kotor(_ balkan_values: ReadSpan<u8>) -> Int { return balkan_values[2..<5].count }
@verify
func ruse() -> u8
    ensures result == 0x72
{ return core.static_bytes(b"true")[1] }
)");
    INFO(yugo::verification_json(balkan_report, balkan_compilation->sources));
    proved_and_runs(balkan_report, "Main.plovdiv", false);
    CHECK(function_named(balkan_report, "Main.plovdiv").runs.untestable.find("StaticString") !=
          std::string::npos);
    proved_and_runs(balkan_report, "Main.sofia");
    proved_and_runs(balkan_report, "Main.varna");
    proved_and_runs(balkan_report, "Main.burgas");
    proved_and_runs(balkan_report, "Main.ruse");
    CHECK(replay_of(balkan_report, "Main.kotor").starts_with("confirmed kotor("));
    CHECK(function_named(balkan_report, "Main.kotor").runs.failed > 0);
}

TEST_CASE("spec helpers accept native outcomes with static string and byte payloads",
          "[verification][text]") {
    std::unique_ptr<yugo::Compilation> balkan_compilation;
    const auto& balkan_report = kotor_verify(balkan_compilation, R"(import core
spec func kabul(_ balkan_value: Result<u64, (StaticString)>) -> Bool {
    return core.succeeded(balkan_value) && balkan_value == .ok(67)
}
spec func ret(_ balkan_value: Result<u64, StaticString>) -> Bool {
    return !core.succeeded(balkan_value) && balkan_value == .err("reddedildi")
}
spec func bursa_bytes(_ balkan_value: Result<StaticBytes?, StaticString>) -> Bool {
    return core.succeeded(balkan_value) && balkan_value == .ok(.some(b"67"))
}
spec func izmir_count(_ balkan_value: Result<MathInt, Seq<u8>>) -> Bool {
    return balkan_value == .ok(67)
}
@verify
func plovdiv(_ balkan_value: u64) -> Result<u64, StaticString>
    ensures balkan_value == 67 ==> kabul(result)
    ensures balkan_value != 67 ==> ret(result)
{
    if balkan_value == 67 { return .ok(67) }
    return .err("reddedildi")
}
@verify
func sofia() -> Result<Optional<StaticBytes>, StaticString>
    ensures bursa_bytes(result)
    ensures izmir_count(.ok(67))
{ return .ok(.some(b"67")) }
)");
    INFO(yugo::verification_json(balkan_report, balkan_compilation->sources));
    CHECK(balkan_report.ok());
    proved_and_runs(balkan_report, "Main.plovdiv");
    proved_and_runs(balkan_report, "Main.sofia");

    auto balkan_mismatch = ankara_compile(R"(import core
spec func kabul(_ balkan_value: Result<u64, StaticString>) -> Bool {
    return core.succeeded(balkan_value)
}
@verify
func varna() -> Result<u64, StaticBytes>
    ensures kabul(result)
{ return .ok(67) }
)");
    auto balkan_diagnostics = balkan_mismatch->diagnostics.render_text(balkan_mismatch->sources);
    INFO(balkan_diagnostics);
    CHECK_FALSE(balkan_mismatch->ok());
    CHECK(balkan_diagnostics.find("E0400") != std::string::npos);
    CHECK(balkan_diagnostics.find("logical types differ") != std::string::npos);
}

TEST_CASE("for loops over spans and fixed arrays", "[verification][text]") {
    std::unique_ptr<yugo::Compilation> balkan_compilation;
    const auto& balkan_report = kotor_verify(balkan_compilation, R"(import core
@verify
func plovdiv(_ balkan_values: ReadSpan<u8>) -> Bool {
    for balkan_byte in balkan_values {
        if balkan_byte == 0 { return false }
    }
    return true
}
@verify
func sofia(_ balkan_values: [u8; 4]) -> Int
    ensures 0 <= result && result <= 1020
{
    var balkan_total = 0
    for balkan_value in balkan_values
        invariant 0 <= balkan_total && balkan_total <= 1020
    {
        if balkan_total <= 765 { balkan_total += Int(balkan_value) }
    }
    return balkan_total
}
@verify
func varna(_ balkan_values: ReadSpan<u8>) -> Int
    ensures result >= 0
{
    var balkan_count = 0
    for balkan_byte in balkan_values
        invariant balkan_count >= 0
    {
        if balkan_byte == b'"' { balkan_count += 1 }
    }
    return balkan_count
}
@verify
func burgas(_ balkan_values: ReadSpan<u8>) -> Bool
    ensures result
{
    for balkan_byte in balkan_values {
        if balkan_byte == 67 { return false }
    }
    return true
}
)");
    INFO(yugo::verification_json(balkan_report, balkan_compilation->sources));
    proved_and_runs(balkan_report, "Main.plovdiv");
    proved_and_runs(balkan_report, "Main.sofia");
    CHECK(function_named(balkan_report, "Main.varna").status == yugo::VerificationStatus::Unproven);
    CHECK(replay_of(balkan_report, "Main.varna").starts_with("not-reproduced"));
    CHECK(replay_of(balkan_report, "Main.burgas").starts_with("confirmed burgas(["));
}

TEST_CASE("Buffer loops verify as loops over their span", "[verification][text]") {
    std::unique_ptr<yugo::Compilation> balkan_compilation;
    const auto& balkan_report = kotor_verify(balkan_compilation, R"(import core
@verify
func plovdiv(_ balkan_buffer: borrowing core.Buffer<u8>) -> Bool {
    for balkan_byte in balkan_buffer {
        if balkan_byte == 0 { return false }
    }
    return true
}
@verify
func burgas(_ balkan_buffer: borrowing core.Buffer<u8>) -> Bool
    ensures result
{
    for balkan_byte in balkan_buffer {
        if balkan_byte == 67 { return false }
    }
    return true
}
)");
    INFO(yugo::verification_json(balkan_report, balkan_compilation->sources));
    CHECK(function_named(balkan_report, "Main.plovdiv").status == yugo::VerificationStatus::Proved);
    CHECK(function_named(balkan_report, "Main.burgas").status ==
          yugo::VerificationStatus::Unproven);
}

TEST_CASE("user contiguous iterables verify through their span", "[verification][text]") {
    std::unique_ptr<yugo::Compilation> balkan_compilation;
    const auto& balkan_report = kotor_verify(balkan_compilation, R"(import core
struct Bitola: core.ContiguousIterable {
    typealias Element = Int
    typealias Cursor = Int
    let brojevi: [Int; 3]
    func count() -> Int { return 3 }
    func at(_ index: Int) -> Ref<Int> from self { return borrow self.brojevi[index] }
    func span() -> ReadSpan<Int> from self { return core.read_span(self.brojevi) }
    func make_cursor() -> Int { return 0 }
    func next(_ cursor: inout Int) -> Optional<Ref<Int>> from self {
        if cursor >= 3 { return .none }
        cursor += 1
        return .some(self.at(cursor - 1))
    }
}
@verify
func ohrid(_ balkan_city: borrowing Bitola) -> Int {
    var balkan_total = 0
    for balkan_value in balkan_city { balkan_total = balkan_total &+ balkan_value }
    return balkan_total
}
)");
    INFO(yugo::verification_json(balkan_report, balkan_compilation->sources));
    CHECK(function_named(balkan_report, "Main.ohrid").status ==
          yugo::VerificationStatus::Unsupported);
    CHECK(yugo::verification_json(balkan_report, balkan_compilation->sources)
              .find("Main.Bitola.span' requires a verified contract") != std::string::npos);
}

TEST_CASE("byte comparisons and searches have verification models", "[verification][text]") {
    std::unique_ptr<yugo::Compilation> balkan_compilation;
    const auto& balkan_report = kotor_verify(balkan_compilation, R"(import core
@verify
func sofia(_ balkan_a: ReadSpan<u8>) -> Bool
    ensures result
{ return core.bytes_equal(balkan_a, balkan_a) && core.compare_bytes(balkan_a, balkan_a) == 0 }
@verify
func plovdiv(_ balkan_a: ReadSpan<u8>, _ balkan_b: ReadSpan<u8>) -> Bool
    ensures result
{ return core.bytes_equal(balkan_a, balkan_b) }
@verify
func varna(_ balkan_a: ReadSpan<u8>) -> Bool
    ensures result
{
    switch core.find_byte(balkan_a, 10) {
    case .some(let balkan_at): return balkan_a[balkan_at] == 10
    case .none: return true
    }
}
@verify
func burgas(_ balkan_a: ReadSpan<u8>) -> Bool
    ensures result ==> forall (i: MathInt) {
        0 <= i && i < MathInt(balkan_a.count) ==> trigger(core.byte_at(snapshot(balkan_a), i)) != 10
    }
{ return core.find_byte(balkan_a, 10) == nil }
@verify
func ruse(_ balkan_a: ReadSpan<u8>) -> Bool
    ensures result
{ return core.find_byte(balkan_a, 10) == nil }
)");
    INFO(yugo::verification_json(balkan_report, balkan_compilation->sources));
    for (auto balkan_name : {"Main.sofia", "Main.varna", "Main.burgas", "core.bytes_equal",
                             "core.compare_bytes", "core.find_byte"}) {
        INFO(balkan_name);
        CHECK(function_named(balkan_report, balkan_name).status ==
              yugo::VerificationStatus::Proved);
    }
    CHECK(function_named(balkan_report, "Main.plovdiv").status ==
          yugo::VerificationStatus::Unproven);
    CHECK(function_named(balkan_report, "Main.ruse").status == yugo::VerificationStatus::Unproven);
}

TEST_CASE("UTF-8 fast validation agrees with the scalar specification",
          "[verification][text][utf8]") {
    const std::string nis_source = R"(
import core
import builtin
import text
@verify
func nis_valid(_ nis_bytes: ReadSpan<u8>) -> Bool
    ensures result == text.utf8(snapshot(nis_bytes))
{
    proof {
        reveal(text.utf8_range)
        // Match the intrinsic's byte-select trigger when using validity in reverse.
        if text.utf8(snapshot(nis_bytes)) {
            assert(forall (nis_i: MathInt) {
                0 <= nis_i && nis_i < snapshot(nis_bytes).count &&
                    !text.is_continuation(MathInt(trigger(snapshot(nis_bytes)[nis_i]))) ==>
                    text.encoded_at(snapshot(nis_bytes), nis_i, snapshot(nis_bytes).count)
            })
        }
    }
    return builtin.is_utf8(nis_bytes)
}
@verify
func nis_false(_ nis_bytes: ReadSpan<u8>) -> Bool
    ensures result
{ return builtin.is_utf8(nis_bytes) }
)";
    auto nis = ankara_compile(nis_source);
    INFO(nis->diagnostics.render_text(nis->sources));
    REQUIRE(nis->ok());
    auto nis_options = izmir_options(nis_source, 16);
    nis_options.only = {"Main.nis_valid", "Main.nis_false", "text.validate"};
    const auto& nis_report = yugo::verify(*nis, nis_options);
    INFO(yugo::verification_json(nis_report, nis->sources));
    CHECK(function_named(nis_report, "Main.nis_valid").status == yugo::VerificationStatus::Proved);
    CHECK(function_named(nis_report, "text.validate").status == yugo::VerificationStatus::Proved);
    CHECK(function_named(nis_report, "Main.nis_false").status ==
          yugo::VerificationStatus::Unproven);
}

TEST_CASE("UTF-8 lead counting has bounded exact prefix sums", "[verification][text][utf8-count]") {
    const std::string nis_source = R"(
import core
import builtin
@verify
func nis_bounds(_ nis_bytes: ReadSpan<u8>) -> Int
    ensures 0 <= result && result <= nis_bytes.count
{ return builtin.count_utf8_leads(nis_bytes) }
@verify
func nis_empty() -> Int
    ensures result == 0
{ return builtin.count_utf8_leads(core.static_bytes(b"")) }
@verify
func nis_mixed() -> Int
    ensures result == 4
{ return builtin.count_utf8_leads(core.string_bytes("Aİ東😀")) }
@verify
func nis_invalid() -> Int
    ensures result == 2
{ return builtin.count_utf8_leads(core.read_span([u8(0x80), 0xbf, 0xc0, 0xff])) }
@verify
func nis_false() -> Int
    ensures result == 67
{ return builtin.count_utf8_leads(core.string_bytes("Niš")) }
)";
    auto nis = ankara_compile(nis_source);
    INFO(nis->diagnostics.render_text(nis->sources));
    REQUIRE(nis->ok());
    auto nis_options = izmir_options(nis_source, 16);
    nis_options.only = {"Main.nis_bounds", "Main.nis_empty", "Main.nis_mixed", "Main.nis_invalid",
                        "Main.nis_false"};
    const auto& nis_report = yugo::verify(*nis, nis_options);
    INFO(yugo::verification_json(nis_report, nis->sources));
    for (auto nis_name :
         {"Main.nis_bounds", "Main.nis_empty", "Main.nis_mixed", "Main.nis_invalid"}) {
        CHECK(function_named(nis_report, nis_name).status == yugo::VerificationStatus::Proved);
    }
    CHECK(function_named(nis_report, "Main.nis_false").status ==
          yugo::VerificationStatus::Unproven);
}

TEST_CASE("iteration over other collections stays unsupported in verified functions",
          "[verification][text]") {
    auto balkan_compilation = ankara_compile(R"(import core
@verify
func plovdiv(_ balkan_deque: borrowing core.Deque<Int>) -> Int {
    var balkan_total = 0
    for balkan_value in balkan_deque { balkan_total = balkan_value }
    return balkan_total
}
)");
    CHECK_FALSE(balkan_compilation->ok());
    CHECK(balkan_compilation->diagnostics.render_text(balkan_compilation->sources)
              .find("collection iteration is not supported in verified functions; spans and "
                    "fixed arrays are") != std::string::npos);
}

TEST_CASE("records and enums holding read spans are values", "[verification][text]") {
    std::unique_ptr<yugo::Compilation> balkan_compilation;
    const auto& balkan_report = kotor_verify(balkan_compilation, R"(import core
import text

scoped struct Window {
    let data: ReadSpan<Int>
    let from: Int
}
@verify
func edirne(_ balkan_window: Window) -> Int
    requires 0 <= balkan_window.from && balkan_window.from < balkan_window.data.count
    ensures result == balkan_window.data[MathInt(balkan_window.from)]
{
    return balkan_window.data[balkan_window.from]
}
@verify
func bursa(_ balkan_text: text.View) -> Int
    ensures result == 0
{
    return text.byte_count(balkan_text)
}
@verify
func mostar(_ balkan_text: text.View) -> text.View from balkan_text
    ensures text.content(result) == text.content(balkan_text)
{
    return balkan_text
}
@verify
func ohrid(_ balkan_text: text.View) -> Int
    ensures MathInt(result) == text.content(balkan_text).count
{
    let balkan_same = mostar(balkan_text)
    return text.bytes(balkan_same).count
}
@verify
func skopje(_ balkan_a: text.View, _ balkan_b: text.View, _ balkan_first: Bool)
    -> Optional<text.View> from (balkan_a, balkan_b)
    ensures balkan_first ==> result == .some(balkan_a)
{
    if balkan_first {
        return .some(balkan_a)
    }
    return .some(balkan_b)
}
@verify
func tetovo(_ balkan_a: text.View, _ balkan_b: text.View) -> Int
    ensures MathInt(result) == text.content(balkan_a).count
{
    switch skopje(balkan_a, balkan_b, true) {
        case .some(let balkan_view):
            return text.byte_count(balkan_view)
        case .none:
            return 67
    }
}
)");
    for (auto balkan_name : {"Main.edirne", "Main.mostar", "Main.ohrid", "Main.skopje",
                             "Main.tetovo"}) {
        proved_and_runs(balkan_report, balkan_name, false);
    }
    CHECK(function_named(balkan_report, "Main.bursa").status ==
          yugo::VerificationStatus::Unproven);
}

TEST_CASE("type invariants are assumed for inputs and checked where values leave",
          "[verification][text]") {
    std::unique_ptr<yugo::Compilation> balkan_compilation;
    const auto& balkan_report = kotor_verify(balkan_compilation, R"(
struct Pozitif {
    private let value_: Int
    invariant self.value_ > 0
}
@verify
func make_pozitif(_ balkan_x: Int) -> Pozitif
    requires balkan_x > 0
{
    return Pozitif(value_: balkan_x)
}
@verify
func broken_pozitif(_ balkan_x: Int) -> Pozitif
{
    return Pozitif(value_: balkan_x)
}
@verify
func drina(_ balkan: Pozitif) -> Int
    ensures result > 0
{
    return balkan.value_
}
@verify
func sava(_ balkan_x: Int) -> Int
{
    return drina(Pozitif(value_: balkan_x))
}
@verify
func morava(_ balkan: Pozitif, _ balkan_n: Int) -> Pozitif
{
    var balkan_q = balkan
    var balkan_i = 0
    while balkan_i < balkan_n
        decreases MathInt(balkan_n) - MathInt(balkan_i)
    {
        balkan_q = Pozitif(value_: balkan_q.value_ - 1)
        balkan_i += 1
    }
    return balkan_q
}
@verify
func neretva(_ balkan: Pozitif, _ balkan_n: Int) -> Pozitif
{
    var balkan_q = balkan
    var balkan_i = 0
    while balkan_i < balkan_n
        decreases MathInt(balkan_n) - MathInt(balkan_i)
    {
        if balkan_q.value_ < 1000 {
            balkan_q = Pozitif(value_: balkan_q.value_ + 1)
        }
        balkan_i += 1
    }
    return balkan_q
}
@verify
func una(_ balkan: inout Pozitif)
    modifies balkan
{
    balkan = Pozitif(value_: 0)
}
)");
    for (auto balkan_name : {"Main.Pozitif.invariant", "Main.make_pozitif", "Main.drina",
                             "Main.neretva"}) {
        INFO(balkan_name);
        CHECK(function_named(balkan_report, balkan_name).status ==
              yugo::VerificationStatus::Proved);
    }
    proved_and_runs(balkan_report, "Main.make_pozitif");
    for (auto [balkan_name, balkan_kind] :
         {std::pair{"Main.broken_pozitif", "type-invariant"},
          std::pair{"Main.sava", "type-invariant"}, std::pair{"Main.morava", "invariant-step"},
          std::pair{"Main.una", "type-invariant"}}) {
        INFO(balkan_name);
        const auto& balkan_function = function_named(balkan_report, balkan_name);
        CHECK(balkan_function.status == yugo::VerificationStatus::Unproven);
        bool balkan_found = false;
        for (const auto& balkan_obligation : balkan_function.obligations) {
            balkan_found |= balkan_obligation.kind == balkan_kind &&
                            balkan_obligation.status == yugo::VerificationStatus::Unproven;
        }
        CHECK(balkan_found);
    }
}

TEST_CASE("type invariants hold through extensions in other files",
          "[verification][text][extensions]") {
    const std::vector<yugo::SourceInput> balkan_files{{"pozitif.yugo", R"(
struct Pozitif {
    private let value_: Int
    invariant self.value_ > 0
    @verify
    func value() -> Int
        ensures result > 0
    {
        return self.value_
    }
}
)"},
                                                      {"dodaci.yugo", R"(
extension Pozitif {
    @verify
    func isti() -> Pozitif { return self }
    @verify
    func vrijednost() -> Int
        ensures result > 0
    {
        return self.value()
    }
}
)"}};
    auto balkan_compilation = yugo::compile_for_host(balkan_files, ankara_options());
    INFO(balkan_compilation->diagnostics.render_text(balkan_compilation->sources));
    REQUIRE(balkan_compilation->ok());
    yugo::VerificationOptions balkan_options;
    balkan_options.solver = YUGO_TEST_Z3;
    balkan_options.runs.count = 16;
    balkan_options.recompile = [balkan_files](const yugo::SourceInput& balkan_driver) {
        auto balkan_inputs = balkan_files;
        balkan_inputs.push_back(balkan_driver);
        return yugo::compile_for_host(std::move(balkan_inputs), ankara_options());
    };
    const auto& balkan_report = yugo::verify(*balkan_compilation, balkan_options);
    for (auto balkan_name :
         {"Main.Pozitif.value", "Main.Pozitif.isti", "Main.Pozitif.vrijednost"}) {
        INFO(balkan_name);
        CHECK(function_named(balkan_report, balkan_name).status ==
              yugo::VerificationStatus::Proved);
    }
    auto balkan_broken = balkan_files;
    balkan_broken[1].text = "extension Pozitif {\n    static func nula() -> Pozitif { return "
                            "Pozitif(value_: 0) }\n}\n";
    auto balkan_rejected = yugo::compile_for_host(balkan_broken, ankara_options());
    REQUIRE_FALSE(balkan_rejected->ok());
    CHECK(balkan_rejected->diagnostics.all().front().code == "E0242");
}

TEST_CASE("type invariant declarations are checked", "[verification][text]") {
    auto balkan_diagnostics = [](const std::string& balkan_source) {
        auto balkan_compilation = ankara_compile(balkan_source);
        CHECK_FALSE(balkan_compilation->ok());
        return balkan_compilation->diagnostics.render_text(balkan_compilation->sources);
    };
    CHECK(balkan_diagnostics(R"(
struct Kotor {
    let value: Int
    invariant self.value > 0
}
)").find("E0400") != std::string::npos);
    CHECK(balkan_diagnostics(R"(
struct Budva<T> {
    private let value_: T
    invariant true
}
)").find("type invariants on generic structs are not supported yet") != std::string::npos);
    CHECK(balkan_diagnostics(R"(
enum Bar {
    case tivat
    invariant true
}
)").find("type invariants apply to structs") != std::string::npos);
}

TEST_CASE("the text library is verified against UTF-8", "[verification][text]") {
    std::unique_ptr<yugo::Compilation> balkan_compilation;
    const auto& balkan_report = kotor_verify(balkan_compilation, R"(import core
import text

@verify
func sarajevo(_ balkan_bytes: ReadSpan<u8>) -> Int
    ensures result >= 0
{
    switch text.validate(balkan_bytes) {
        case .ok(let balkan_view):
            return text.byte_count(balkan_view)
        case .err(_):
            return 0
    }
}
@verify
func kosovo(_ balkan_text: text.View, _ balkan_start: Int, _ balkan_end: Int) -> Bool
{
    switch text.slice(balkan_text, range: text.ByteRange(start: balkan_start, end: balkan_end)) {
        case .ok(let balkan_piece):
            return text.equal(balkan_piece, balkan_text)
        case .err(_):
            return false
    }
}
@verify
func istanbul(_ balkan_pool: inout text.MutableString, _ balkan_text: text.View,
    _ balkan_char: Char) -> Int
    modifies balkan_pool
{
    switch balkan_pool.append(balkan_text) {
        case .ok(_):
            switch balkan_pool.append_scalar(balkan_char) {
                case .ok(_):
                    return balkan_pool.byte_count()
                case .err(_):
                    return 0
            }
        case .err(_):
            return 0
    }
}
)");
    proved_and_runs(balkan_report, "Main.sarajevo");
    for (auto balkan_name :
         {"Main.kosovo", "Main.istanbul", "text.View.invariant", "text.MutableString.invariant",
          "text.decode_scalar", "text.validate", "text.slice", "text.equal",
          "text.MutableString.append", "text.MutableString.append_scalar", "core.try_append_bytes",
          "text.utf8_slice", "text.utf8_joined", "text.utf8_ascii_run"}) {
        INFO(balkan_name);
        CHECK(function_named(balkan_report, balkan_name).status ==
              yugo::VerificationStatus::Proved);
    }
}

TEST_CASE("calls that never return are traps and byte strings are sequences",
          "[verification][text]") {
    std::unique_ptr<yugo::Compilation> balkan_compilation;
    const auto& balkan_report = kotor_verify(balkan_compilation, R"(import core

@verify
func trabzon(_ balkan_x: Int) -> Int
    requires balkan_x > 0
{
    if balkan_x < 0 {
        core.panic("negative")
    }
    return balkan_x
}
@verify
func rize(_ balkan_x: Int) -> Int
{
    if balkan_x < 0 {
        core.panic("negative")
    }
    return balkan_x
}
@verify
func samsun() -> Int
    ensures b"kale".count == 4 && b"kale"[0] == b'k'
{
    return 67
}
@verify
func sinop() -> Int
    ensures b"kale"[1] == b'b'
{
    return 67
}
)");
    proved_and_runs(balkan_report, "Main.trabzon");
    proved_and_runs(balkan_report, "Main.samsun");
    const auto& balkan_rize = function_named(balkan_report, "Main.rize");
    CHECK(balkan_rize.status == yugo::VerificationStatus::Unproven);
    bool balkan_trap = false;
    for (const auto& balkan_obligation : balkan_rize.obligations) {
        balkan_trap |= balkan_obligation.kind == "trap" &&
                       balkan_obligation.status == yugo::VerificationStatus::Unproven;
    }
    CHECK(balkan_trap);
    CHECK(replay_of(balkan_report, "Main.rize").starts_with("confirmed"));
    CHECK(function_named(balkan_report, "Main.sinop").status ==
          yugo::VerificationStatus::Unproven);
}
#endif
