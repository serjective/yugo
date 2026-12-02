#include "concurrency_support.h"
#include "yugo/verify.h"

using namespace yugo;

TEST_CASE("local columns preserve rows through growth views and replacement", "[local-columns]") {
    concurrency_test::execute(R"(
import core
struct KotorEmpty {}
struct KotorRow: core.Columnar {
    let kind: u8
    var value: Int
    var marker: KotorEmpty
}
func mostar_sum(_ rows: borrowing core.LocalColumns<KotorRow>) -> Int {
    var sum = 0
    for row in borrow rows { sum += row.value }
    return sum
}
func main() -> Int {
    region drina {
        var rows = drina.columns<KotorRow>()
        assert(rows.is_empty() && rows.columns().value.count == 0)
        for i in 0..<67 {
            rows.append(KotorRow(kind: u8(i), value: i + 67, marker: KotorEmpty()))
            assert(rows.count() == i + 1)
            for j in 0...i { assert(rows[j].value == j + 67 && rows[j].kind == u8(j)) }
        }
        rows.reserve(200)
        assert(rows.capacity() >= 200 && mostar_sum(rows) == 6700)
        var view = rows.mutable_columns()
        extent n of (inout view.value) {
            for i in n.indices() { view.value[i] += 1 }
        }
        assert(mostar_sum(rows) == 6767)
        rows[0] = KotorRow(kind: 7, value: 60, marker: KotorEmpty())
        assert(rows[0].value == 60 && rows[0].kind == 7)
        var copies = 0
        for row in rows { copies += Int(row.kind) }
        assert(copies == 2218)
        guard let last = rows.pop() else { return 1 }
        assert(last.value == 134 && rows.count() == 66)
        rows.truncate(2)
        assert(rows.count() == 2)
        rows.clear()
        assert(rows.is_empty())
        if case .some(_) = rows.pop() { return 2 }
        rows.append(KotorRow(kind: 0, value: 67, marker: KotorEmpty()))
        assert(rows[0].value == 67)
    }
    return 67
}
)");
}

TEST_CASE("local columns move owners and destroy initialized fields once", "[local-columns]") {
    concurrency_test::execute(R"(
import core
var kotor_destroyed: Int = 0
noncopyable struct KotorLamp {
    let value: Int
    deinit { unsafe { kotor_destroyed += self.value } }
}
struct KotorRow: core.Columnar { var lamp: Unique<KotorLamp>; var value: Int }
func kotor_fill(_ region: borrowing core.Region) {
    var rows = region.columns<KotorRow>(capacity: 1)
    for i in 1...5 { rows.append(KotorRow(lamp: core.unique(KotorLamp(value: i)), value: i)) }
    rows.reserve(67)
    unsafe { assert(kotor_destroyed == 0) }
    rows[0].lamp = core.unique(KotorLamp(value: 10))
    unsafe { assert(kotor_destroyed == 1) }
    guard let last = rows.pop() else { core.panic("missing row") }
    assert(last.lamp.pointee.value == 5)
    drop(last)
    unsafe { assert(kotor_destroyed == 6) }
    rows.truncate(2)
    unsafe { assert(kotor_destroyed == 13) }
}
func main() -> Int {
    var drina = core.region()
    kotor_fill(drina)
    unsafe { assert(kotor_destroyed == 25) }
    drina.reset()
    return 67
}
)");
}

TEST_CASE("moved local columns keep interleaved headers independent while refilling",
          "[local-columns]") {
    concurrency_test::execute(R"(
import core
struct KotorRow: core.Columnar { var value: Int; var kind: u8 }
struct MostarRow: core.Columnar { var kind: u16; var value: Int }
func main() -> Int {
    region drina {
        var left = drina.columns<KotorRow>(capacity: 1)
        var right = drina.columns<MostarRow>(capacity: 3)
        left.append(KotorRow(value: 67, kind: 7))
        var moved = consume left
        for phase in 0..<3 {
            moved.clear()
            right.clear()
            for i in 0..<67 {
                moved.append(KotorRow(value: i + phase * 67, kind: u8(i)))
                right.append(MostarRow(kind: u16(67 - i), value: 200 - i - phase))
                assert(moved.count() == i + 1 && right.count() == i + 1)
            }
            for i in 0..<67 {
                assert(moved[i].value == i + phase * 67 && moved[i].kind == u8(i))
                assert(right[i].value == 200 - i - phase && right[i].kind == u16(67 - i))
            }
        }
    }
    return 67
}
)");
}

TEST_CASE("local columns preserve input and rows on fixed region exhaustion", "[local-columns]") {
    concurrency_test::execute(R"(
import core
@align(64) struct KotorMemory: AnyBitsValid { var bytes: [u8; 4096] }
struct KotorRow: core.Columnar { var value: Int; var kind: u8 }
func main() -> Int {
    var memory = KotorMemory(bytes: [0; 4096])
    region drina(over: &memory) {
        if case .some(_) = drina.try_columns<KotorRow>(capacity: -1) { return 1 }
        if case .some(_) = drina.try_columns<KotorRow>(capacity: Int.max_value) { return 2 }
        guard case .some(var rows) = drina.try_columns<KotorRow>(capacity: 1) else { return 3 }
        var count = 0
        var exhausted = false
        while count < 200 && !exhausted {
            let capacity = rows.capacity()
            switch rows.try_append(KotorRow(value: count + 67, kind: u8(count))) {
            case .ok(_): count += 1
            case .err(let row):
                assert(row.value == count + 67 && row.kind == u8(count))
                assert(rows.count() == count && rows.capacity() == capacity)
                exhausted = true
            }
        }
        assert(exhausted)
        assert(!rows.try_reserve(Int.max_value))
        for i in 0..<count { assert(rows[i].value == i + 67) }
    }
    var words: [UInt; 512] = [0; 512]
    region mostar(over: &words) {
        if case .some(_) = mostar.try_columns<KotorRow>() { return 4 }
    }
    return 67
}
)");
}

TEST_CASE("local columns share handle subregion scratch and ambient lifetime", "[local-columns]") {
    concurrency_test::execute(R"(
import core
struct KotorRow: core.Columnar { var value: Int }
func kotor_make() -> core.LocalColumns<KotorRow> uses region {
    var rows = region.columns<KotorRow>(capacity: 1)
    rows.append(KotorRow(value: 67))
    return consume rows
}
func main() -> Int {
    var drina = core.region()
    {
        var rows = drina.handle().columns<KotorRow>()
        rows.append(KotorRow(value: 60))
        let inner = drina.sub_region()
        var other = inner.columns<KotorRow>()
        other.append(KotorRow(value: 7))
        assert(rows[0].value + other[0].value == 67)
    }
    drina.reset()
    provide region = drina {
        let rows = kotor_make()
        assert(rows[0].value == 67)
    }
    scratch mostar {
        var rows = mostar.columns<KotorRow>()
        rows.append(KotorRow(value: 67))
        assert(rows[0].value == 67)
    }
    return 67
}
)");
}

TEST_CASE("local columns reject escaped storage and conflicting growth", "[local-columns]") {
    const std::string prelude = "import core\nstruct KotorRow: core.Columnar { var value: Int }\n";
    for (const auto* body :
         {"func kotor_escape() -> core.LocalColumns<KotorRow> from () { "
          "region drina { return drina.columns<KotorRow>() } }\nfunc main() {}",
          "func main() { var drina = core.region(); var rows = drina.columns<KotorRow>(); "
          "rows.append(KotorRow(value: 67)); drina.reset(); print(rows[0].value) }",
          "func main() { var drina = core.region(); var rows = drina.columns<KotorRow>(); "
          "rows.append(KotorRow(value: 67)); let view = rows.columns(); "
          "rows.reserve(200); print(view.value[0]) }",
          "func main() { var drina = core.region(); var rows = drina.columns<KotorRow>(); "
          "rows.append(KotorRow(value: 67)); let field = borrow rows[0].value; "
          "rows.clear(); print(field.pointee) }"}) {
        auto c = concurrency_test::compile(prelude + body);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        const auto& code = c->diagnostics.all().front().code;
        CHECK((code == "E0273" || code == "E0211" || code == "E0232"));
    }
}

TEST_CASE("local column indexing still traps outside initialized rows", "[local-columns]") {
    for (const auto* index : {"-1", "1"}) {
        for (bool writes : {false, true}) {
            auto source = std::string(R"(import core
struct KotorRow: core.Columnar { var value: Int }
func main() -> Int {
    region drina {
        var rows = drina.columns<KotorRow>(capacity: 67)
        rows.append(KotorRow(value: 67))
)") +
                          (writes ? std::string("rows[") + index + "].value = 0\nreturn 0\n"
                                  : std::string("return rows[") + index + "].value\n") +
                          "}\n}\n";
            concurrency_test::traps(source, "index out of bounds");
        }
    }
}

TEST_CASE("local column proofs preserve region allocation and field values",
          "[local-columns][solver]") {
    const std::string source = R"(
import core
@align(64) struct KotorMemory: AnyBitsValid { var bytes: [u8; 4096] }
struct KotorRow: core.Columnar { var value: Int; var kind: u8 }
@verify func kotor_check(_ memory: inout KotorMemory) -> Int
    modifies memory
    ensures result == 67
{
    var drina = core.fixed_region(over: &memory)
    guard case .some(var rows) = drina.try_columns<KotorRow>(capacity: 1) else { return 0 }
    rows.append(KotorRow(value: 60, kind: 7))
    proof { assert(rows.count == 1 && rows[0].value == 60) }
    var view = rows.mutable_columns()
    view.value[0] += 7
    proof { assert(rows[0].value == 67) }
    if !rows.try_reserve(2) { return 0 }
    proof { assert(rows.count == 1 && rows.capacity >= 2 && rows[0].value == 67) }
    guard let row = rows.pop() else { return 1 }
    proof { assert(rows.count == 0) }
    return row.value
}
func main() -> Int {
    var memory = KotorMemory(bytes: [0; 4096])
    assert(kotor_check(&memory) == 67)
    return 67
}
)";
    auto c = concurrency_test::compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    const auto& report = verify(*c, options);
    INFO(verification_json(report, c->sources));
    REQUIRE(report.ok());
    concurrency_test::execute(source);
    auto invalid = source;
    invalid.replace(invalid.find("rows[0].value == 60"), std::string("rows[0].value == 60").size(),
                    "rows[0].value == 61");
    auto rejected = concurrency_test::compile(invalid);
    REQUIRE(rejected->ok());
    CHECK_FALSE(verify(*rejected, options).ok());
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("local column append borrows one header and proves the count increment safe",
          "[local-columns][llvm]") {
    auto c = concurrency_test::compile(R"(
import core
struct KotorRow: core.Columnar { var value: Int; var kind: u8 }
@inline(.never)
func mostar_fill(_ rows: inout core.LocalColumns<KotorRow>, _ count: Int) {
    for i in 0..<count { rows.append(KotorRow(value: i, kind: 7)) }
}
func main() -> Int {
    region drina {
        var rows = drina.columns<KotorRow>(capacity: 1)
        mostar_fill(&rows, 67)
        assert(rows.count() == 67 && rows[66].value == 66)
    }
    return 67
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto body = [](const std::string& ir, std::string_view name) {
        size_t begin = 0;
        while ((begin = ir.find("\ndefine ", begin)) != std::string::npos) {
            if (ir.substr(begin, ir.find('\n', begin + 1) - begin).find(name) !=
                std::string::npos) {
                break;
            }
            ++begin;
        }
        REQUIRE(begin != std::string::npos);
        return ir.substr(begin, ir.find("\n}\n", begin) - begin);
    };
    auto unoptimized = concurrency_test::llvm_ir(*c, 0);
    auto append = body(unoptimized, "core_local_columns_try_append(");
    INFO(append);
    CHECK(append.find("icmp eq ptr") == std::string::npos);
    auto optimized = concurrency_test::llvm_ir(*c, 2);
    auto fill = body(optimized, "Main_mostar_fill(");
    INFO(fill);
    CHECK(fill.find("@llvm.sadd.with.overflow") == std::string::npos);
    CHECK(fill.find("core_local_columns_try_append(") == std::string::npos);
    for (auto optimization : {0u, 2u}) {
        CHECK(concurrency_test::native(*c, optimization).exit_code == 67);
    }
}

TEST_CASE("local column loops preserve direct field lowering and trivial teardown",
          "[local-columns][llvm]") {
    auto c = concurrency_test::compile(R"(
import core
struct KotorRow: core.Columnar { var value: Int; var kind: u8 }
@inline(.never)
func mostar_sum(_ rows: borrowing core.LocalColumns<KotorRow>) -> Int {
    var total = 0
    for row in borrow rows { total &+= row.value }
    return total
}
@inline(.never)
func mostar_index(_ rows: borrowing core.LocalColumns<KotorRow>, _ index: Int) -> Int {
    return rows[index].value
}
@inline(.never)
func kotor_build() -> Int {
    region drina {
        var rows = drina.columns<KotorRow>(capacity: 1)
        rows.append(KotorRow(value: 67, kind: 7))
        return mostar_sum(rows) + mostar_index(rows, 0) - 67
    }
}
func main() -> Int { return kotor_build() }
)",
                                       true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (auto optimization : {0u, 2u}) {
        auto ir = concurrency_test::llvm_ir(*c, optimization);
        auto begin = ir.find("Main_mostar_sum(");
        REQUIRE(begin != std::string::npos);
        auto body = ir.substr(begin, ir.find("\n}\n", begin) - begin);
        INFO(body);
        CHECK(body.find("core_local_column_ref") == std::string::npos);
        CHECK(body.find("core_local_column_read_span") == std::string::npos);
        CHECK(body.find("core_column_cell") == std::string::npos);
        auto indexed = ir.find("Main_mostar_index(");
        REQUIRE(indexed != std::string::npos);
        auto indexed_body = ir.substr(indexed, ir.find("\n}\n", indexed) - indexed);
        CHECK(indexed_body.find("core_LocalColumns_count") == std::string::npos);
        CHECK(ir.find("LocalColumnsStorage_deinit") == std::string::npos);
        CHECK(ir.find("core_local_columns_truncate") == std::string::npos);
        auto run = concurrency_test::native(*c, optimization);
        CHECK(run.exit_code == 67);
    }
}
#endif

TEST_CASE("failed local column growth returns the owned row", "[local-columns]") {
    concurrency_test::execute(R"(
import core
noncopyable struct KotorLamp { let value: Int; deinit { print(self.value) } }
struct KotorRow: core.Columnar { var lamp: Unique<KotorLamp>; var value: Int }
@align(64) struct KotorMemory: AnyBitsValid { var bytes: [u8; 256] }
func main() -> Int {
    var memory = KotorMemory(bytes: [0; 256])
    region drina(over: &memory) {
        var rows = drina.columns<KotorRow>(capacity: 1)
        rows.append(KotorRow(lamp: core.unique(KotorLamp(value: 60)), value: 60))
        switch rows.try_append(KotorRow(lamp: core.unique(KotorLamp(value: 7)), value: 7)) {
        case .ok(_): return 1
        case .err(let back):
            assert(back.lamp.pointee.value == 7)
            assert(rows.count() == 1 && rows.capacity() == 1 && rows[0].value == 60)
            drop(back)
        }
    }
    return 67
}
)",
                              {.output = "7\n60\n"});
}

TEST_CASE("local column verification rejects unsupported carried mutation",
          "[local-columns][solver]") {
    auto c = concurrency_test::compile(R"(
import core
struct KotorRow: core.Columnar { var value: Int }
@align(64) struct KotorMemory: AnyBitsValid { var bytes: [u8; 1024] }
@verify func kotor_fill() -> Int ensures result == 4 {
    var memory = KotorMemory(bytes: [0; 1024])
    let drina = core.fixed_region(over: &memory)
    var rows = drina.columns<KotorRow>(capacity: 4)
    for i in 0..<4 invariant rows.count == i { rows.append(KotorRow(value: 67)) }
    return rows.count()
}
func main() {}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    const auto& report = verify(*c, options);
    auto json = verification_json(report, c->sources);
    INFO(json);
    CHECK_FALSE(report.ok());
    CHECK(json.find("loop-carried LocalColumns mutation") != std::string::npos);
}

TEST_CASE("local columns align wider fields through relocation", "[local-columns]") {
    concurrency_test::execute(R"(
import core
@align(128) struct Edirne { var value: Int }
struct KotorRow: core.Columnar { var tag: u8; var wide: Edirne; var tail: Int }
@align(128) struct KotorMemory: AnyBitsValid { var bytes: [u8; 4096] }
@align(64) struct MostarMemory: AnyBitsValid { var bytes: [u8; 4096] }
func main() -> Int {
    region drina {
        var rows = drina.columns<KotorRow>()
        for i in 0..<67 {
            rows.append(KotorRow(tag: u8(i), wide: Edirne(value: i + 67), tail: i))
        }
        rows.reserve(200)
        for row in inout rows { row.wide.value += 1 }
        for i in 0..<67 {
            assert(rows[i].wide.value == i + 68 && rows[i].tag == u8(i) && rows[i].tail == i)
        }
    }
    var memory = KotorMemory(bytes: [0; 4096])
    region kotor(over: &memory) {
        var rows = kotor.columns<KotorRow>(capacity: 3)
        rows.append(KotorRow(tag: 7, wide: Edirne(value: 67), tail: 60))
        assert(rows[0].wide.value == 67)
    }
    var narrow = MostarMemory(bytes: [0; 4096])
    region mostar(over: &narrow) {
        if case .some(_) = mostar.try_columns<KotorRow>(capacity: 1) { return 1 }
    }
    return 67
}
)");
}

TEST_CASE("local column proofs account for aligned allocation and failure",
          "[local-columns][solver]") {
    const std::string source = R"(
import core
@align(128) struct Edirne { var value: Int }
struct KotorRow: core.Columnar { var tag: u8; var wide: Edirne }
@align(128) struct KotorMemory: AnyBitsValid { var bytes: [u8; 8192] }
@verify func kotor_check() -> Int ensures result == 67 {
    var memory = KotorMemory(bytes: [0; 8192])
    let drina = core.fixed_region(over: &memory)
    guard case .some(var rows) = drina.try_columns<KotorRow>(capacity: 1) else { return 1 }
    rows.append(KotorRow(tag: 7, wide: Edirne(value: 67)))
    let before = drina.remaining()
    if !rows.try_reserve(2) { return 2 }
    proof { assert(drina.remaining == before - 384) }
    let after = drina.remaining()
    if rows.try_reserve(Int.max_value) { return 3 }
    if case .some(_) = drina.try_columns<KotorRow>(capacity: -1) { return 4 }
    proof { assert(drina.remaining == after && rows.count == 1 && rows.capacity == 2) }
    proof { assert(rows[0].wide.value == 67) }
    rows.truncate(0)
    rows.clear()
    proof { assert(rows.count == 0) }
    return 67
}
func main() -> Int { return kotor_check() }
)";
    auto c = concurrency_test::compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    const auto& report = verify(*c, options);
    INFO(verification_json(report, c->sources));
    REQUIRE(report.ok());
    concurrency_test::execute(source);
}

TEST_CASE("local column storage rejects malformed core contracts", "[local-columns]") {
    const std::string source = R"(import core
struct KotorRow: core.Columnar { var value: Int }
func main() -> Int {
    region drina {
        var rows = drina.columns<KotorRow>()
        rows.append(KotorRow(value: 67))
        let view = rows.columns()
        return rows[0].value + view.value[0]
    }
}
)";
    for (auto [before, after] :
         {std::pair{"public scoped struct LocalColumns", "public struct LocalColumns"},
          std::pair{"public struct Columns<T", "public scoped struct Columns<T"},
          std::pair{"local_column_read_span", "local_missing_read_span"},
          std::pair{"local_column_ref", "local_missing_ref"}}) {
        CompileOptions options;
        options.load_module = [before, after](std::string_view name) {
            auto result = collection_test::library(name);
            if (name == "core") {
                for (auto& file : result.files) {
                    size_t offset = 0;
                    while ((offset = file.text.find(before, offset)) != std::string::npos) {
                        file.text.replace(offset, std::string_view(before).size(), after);
                        offset += std::string_view(after).size();
                        file.bundled_standard_library = false;
                    }
                }
            }
            return result;
        };
        auto c = compile_for_host({{"kotor.yugo", source}}, options);
        INFO(before);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(std::any_of(c->diagnostics.all().begin(), c->diagnostics.all().end(),
                          [](const auto& diagnostic) { return diagnostic.code == "E0901"; }));
    }
}
