#include "concurrency_support.h"
#include "yugo/backend.h"
#include "yugo/cfg/layout.h"
#include "yugo/frontend.h"
#include "yugo/mir.h"
#include "yugo/system_host.h"
#include "yugo/verify.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
using concurrency_test::compile;
using concurrency_test::Expectation;
using concurrency_test::traps;

TEST_CASE("indexed columns preserve random reads and writes through view parameters",
          "[columns][indexed]") {
    concurrency_test::execute(R"yugo(
import core
struct EdirneNode: core.Columnar {
    let child: Int
    var value: Int
    let kind: u8
}
@inline(.never)
func belgrade_rows(_ rows: inout core.Columns<EdirneNode>) -> Int {
    var result = 0
    for i in 0..<rows.count() {
        let child = rows[i].child
        result += rows[child].value + Int(rows[child].kind)
        rows[i].value = rows[child].value + 1
    }
    return result
}
@inline(.never)
func sarajevo_view(_ view: core.ColumnsWrite<EdirneNode>) -> Int {
    var result = 0
    for i in 0..<view.child.count {
        let child = view.child[i]
        result += view.value[child] + Int(view.kind[child])
        view.value[i] = view.value[child] + 1
    }
    return result
}
@inline(.never)
func mostar_read(_ view: borrowing core.ColumnsRead<EdirneNode>) -> Int {
    var result = 0
    for i in 0..<view.child.count {
        result += view.value[view.child[i]]
    }
    return result
}
func ohrid_check(_ count: Int) -> Bool {
    var rows = core.columns<EdirneNode>(capacity: count)
    var other = core.columns<EdirneNode>(capacity: count)
    for i in 0..<count {
        let child = if i == 0 { 0 } else { ((i * 40503 + 67) ^ (i >> 3)) % i }
        let node = EdirneNode(child: child, value: i + 67, kind: u8(i % 19))
        rows.append(node)
        other.append(node)
    }
    for pass in 0..<3 {
        let first = belgrade_rows(&rows)
        let view = other.mutable_columns()
        if first != sarajevo_view(consume view) { return false }
    }
    let first = rows.columns()
    let second = other.columns()
    if mostar_read(first) != mostar_read(second) { return false }
    for i in 0..<count {
        if first.value[i] != second.value[i] { return false }
    }
    return true
}
func main() -> Int {
    if !ohrid_check(0) || !ohrid_check(1) || !ohrid_check(67) { return 1 }
    return 67
}
)yugo");
}

TEST_CASE("indexed columns reload metadata after growth and replacement",
          "[columns][indexed][lifetimes]") {
    concurrency_test::execute(R"yugo(
import core
struct BursaRow: core.Columnar { var value: Int }
@inline(.never)
func ankara_grow(_ rows: inout core.Columns<BursaRow>, _ value: Int) {
    rows.append(BursaRow(value: value))
}
@inline(.never)
func skopje_replace(_ rows: inout core.Columns<BursaRow>) {
    rows = core.columns_repeating<BursaRow>(BursaRow(value: 67), count: 1)
}
func main() -> Int {
    var rows = core.columns<BursaRow>(capacity: 0)
    for i in 0..<67 {
        ankara_grow(&rows, i)
        if rows[i].value != i { return 1 }
        rows[i].value += 1
        rows.reserve((i + 1) * 2)
        if rows[i].value != i + 1 { return 2 }
    }
    skopje_replace(&rows)
    if rows[0].value != 67 { return 3 }
    return rows.count() + 66
}
)yugo");
}

TEST_CASE("indexed columns retain signed and child bounds checks", "[columns][indexed][traps]") {
    for (const auto& index : {"-1", "67"}) {
        for (bool view : {false, true}) {
            auto read = view ? "let v = rows.columns()\n return v.value[v.child[0]]"
                             : "return rows[rows[0].child].value";
            traps(std::string(R"yugo(
import core
struct PrizrenRow: core.Columnar { let child: Int
    var value: Int }
func main() -> Int {
    var rows = core.columns_repeating<PrizrenRow>(PrizrenRow(child: )yugo") +
                      index + ", value: 67), count: 1)\n" + read + "\n}",
                  "index out of bounds");
        }
    }
}

TEST_CASE("indexed column writes retain bounds checks through view parameters",
          "[columns][indexed][traps]") {
    for (const auto& index : {"-1", "67"}) {
        traps(std::string(R"yugo(
import core
struct AnkaraRow: core.Columnar { var value: Int }
@inline(.never)
func edirne_write(_ view: core.ColumnsWrite<AnkaraRow>, _ index: Int) {
    view.value[index] = 67
}
func main() {
    var rows = core.columns_repeating<AnkaraRow>(AnkaraRow(value: 0), count: 1)
    let view = rows.mutable_columns()
    edirne_write(consume view, )yugo") +
                  index + ")\n}",
              "index out of bounds");
    }
}

TEST_CASE("indexed columns preserve zero-sized fields and whole-view calls",
          "[columns][indexed][lifetimes]") {
    concurrency_test::execute(R"yugo(
import core
struct EdirneEmpty {}
struct PrizrenEntry: core.Columnar { var marker: EdirneEmpty; var value: Int }
@inline(.never)
func kotor_read(_ view: borrowing core.ColumnsRead<PrizrenEntry>) -> Int {
    return view.value[0]
}
@inline(.never)
func ohrid_read(_ view: borrowing core.ColumnsRead<PrizrenEntry>) -> Int {
    let first = view.value[0]
    return first + kotor_read(view) + view.value[0]
}
func main() -> Int {
    var rows = core.columns_repeating<PrizrenEntry>(PrizrenEntry(marker: EdirneEmpty(), value: 20), count: 1)
    rows[0].marker = EdirneEmpty()
    let writes = rows.mutable_columns()
    writes.marker[0] = EdirneEmpty()
    writes.value[0] = 21
    let reads = rows.columns()
    return ohrid_read(reads) + 4
}
)yugo");
}

TEST_CASE("column view construction checks equal lengths in arbitrary MIR",
          "[columns][indexed][mir][hardening]") {
    for (bool writable : {false, true}) {
        auto c = compile(std::string(R"yugo(
import core
struct MostarRow: core.Columnar { var left: Int; var right: u8 }
func main() -> Int {
    var rows = core.columns_repeating<MostarRow>(MostarRow(left: 67, right: 0), count: 1)
    let view = rows.)yugo") +
                         (writable ? "mutable_columns()" : "columns()") +
                         "\n return Int(view.right[0]) + 67\n}");
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        bool changed = false;
        for (auto& fn : c->module.functions) {
            for (auto& block : fn.blocks) {
                for (size_t i = 0; i < block.instructions.size(); ++i) {
                    auto& in = block.instructions[i];
                    if (in.op != mir::Op::Raw ||
                        (in.raw != cfg::RawOp::WriteSpan &&
                         in.raw != cfg::RawOp::AnchoredReadSpan) ||
                        in.element_type.value != mir::builtin(mir::Builtin::U8).value) {
                        continue;
                    }
                    // A valid empty span alongside the other column's one-element
                    // span is structurally well typed, but is not a valid row view.
                    auto count = mir::LocalId{static_cast<uint32_t>(fn.locals.size())};
                    fn.locals.push_back({"prizren_count", mir::builtin(mir::Builtin::I64), {}});
                    mir::Instruction zero;
                    zero.op = mir::Op::Constant;
                    zero.result = count;
                    zero.span = in.span;
                    in.operands.back() = count;
                    block.instructions.insert(block.instructions.begin() + i, std::move(zero));
                    ++i;
                    changed = true;
                }
            }
        }
        REQUIRE(changed);
        Diagnostics diagnostics;
        REQUIRE(mir::verify(c->module, diagnostics));
        auto result = mir::interpret(c->module, {}, 50000000);
        CHECK(result.error.find("inconsistent column view lengths") != std::string::npos);
#ifdef YUGO_HAS_LLVM
        for (unsigned optimization : {0u, 2u}) {
            auto run = concurrency_test::native(*c, optimization);
            CHECK(run.exit_code != 0);
            CHECK(run.err.find("inconsistent column view lengths") != std::string::npos);
        }
#endif
    }
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("indexed column loops hoist metadata and retain only child bounds checks",
          "[columns][indexed][llvm]") {
    for (bool view : {false, true}) {
        auto source = std::string(R"yugo(
import core
struct BosnaRow: core.Columnar { let left: u32; let right: u32; var value: u32; let kind: u8 }
@inline(.never)
func sarajevo(_ rows: )yugo") +
                      (view ? "core.ColumnsWrite<BosnaRow>" : "inout core.Columns<BosnaRow>") +
                      R"yugo(, _ phase: u32) -> u64 {
    var sum: u64 = 0
    for i in 0..<)yugo" +
                      (view ? "rows.left.count" : "rows.count()") + " {\n";
        auto field = [&](std::string_view name, std::string_view index) {
            return view ? "rows." + std::string(name) + "[" + std::string(index) + "]"
                        : "rows[" + std::string(index) + "]." + std::string(name);
        };
        source += "let left = Int(" + field("left", "i") + ")\nlet right = Int(" +
                  field("right", "i") + ")\nsum = sum &+ u64(" + field("value", "left") +
                  ") &+ u64(" + field("kind", "right") + ")\n" + field("value", "i") + " = " +
                  field("value", "left") + " &+ phase\n}\nreturn sum\n}\n";
        source += R"yugo(func main() -> Int {
    var rows = core.columns_repeating<BosnaRow>(BosnaRow(left: 0, right: 1, value: 67, kind: 1), count: 2)
)yugo";
        source +=
            view ? "let view = rows.mutable_columns()\n return Int(sarajevo(consume view, 1))\n}"
                 : "return Int(sarajevo(&rows, 1))\n}";
        auto c = compile(source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        if (!view) {
            auto body = concurrency_test::llvm_function_body(concurrency_test::llvm_ir(*c, 0),
                                                             "@yugo_Main_sarajevo_");
            // Each starts_ lookup uses the field ordinal, even when several fields have
            // the same type. Row indices still need their own dynamic bounds checks.
            INFO(body);
            CHECK(body.find("i64 0, i64 2") != std::string::npos);
            CHECK(body.find("i64 0, i64 %") == std::string::npos);
            CHECK(body.find("icmp uge i64") != std::string::npos);
        }
        auto body = concurrency_test::llvm_function_body(concurrency_test::llvm_ir(*c, 2),
                                                         "@yugo_Main_sarajevo_");
        INFO(body);
        CHECK(body.find("icmp eq ptr") == std::string::npos);
        auto loop = body.find(" = phi ");
        REQUIRE(loop != std::string::npos);
        auto hot = body.substr(loop);
        CHECK(hot.find("load ptr") == std::string::npos);
        size_t traps = 0;
        for (auto at = hot.find("@_yugo_rt_trap("); at != std::string::npos;
             at = hot.find("@_yugo_rt_trap(", at + 1)) {
            ++traps;
        }
        CHECK(traps == 2);
    }
}
#endif

namespace {
std::vector<std::string> error_codes(const std::string& source) {
    auto c = compile(source);
    std::vector<std::string> codes;
    for (const auto& diagnostic : c->diagnostics.all()) {
        if (diagnostic.severity == Severity::Error) {
            codes.push_back(diagnostic.code);
        }
    }
    return codes;
}
const Diagnostic* find_error(const Compilation& c, std::string_view code) {
    for (const auto& diagnostic : c.diagnostics.all()) {
        if (diagnostic.code == code) {
            return &diagnostic;
        }
    }
    return nullptr;
}
void execute_io(const std::string& source, const Expectation& expected) {
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            auto c = compile(source, checking, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            mir::VirtualSystem system({});
            mir::InterpretOptions options;
            options.steps = 100000000;
            options.system = &system;
            auto result = mir::interpret(c->module, options);
            INFO(result.error);
            REQUIRE(result.ok());
            CHECK(result.result == expected.exit);
            CHECK(result.output == expected.output);
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                auto run = concurrency_test::native(*c, optimization);
                INFO(run.err);
                CHECK(run.exit_code == static_cast<int>(expected.exit));
                CHECK(run.out == expected.output);
            }
#endif
        }
    }
}
const char* const kotor_types = R"yugo(
import core
import io

struct Vec2: core.Format {
    var x: f64
    var y: f64
}
struct KotorParticle: core.Columnar, core.Format {
    var position: Vec2
    var velocity: Vec2
    var tag: u8
    var age: Int
    func speed() -> f64 { return self.velocity.x + self.velocity.y }
}
)yugo";
} // namespace

TEST_CASE("fixed columns store each field of the element in its own array",
          "[columns][target-layout]") {
    auto c = compile(std::string(kotor_types) + R"yugo(
struct Carrier: core.Columnar {
    var owner: Shared<Int>
    var flag: Bool
}
func main() -> Int {
    let rows = core.fixed_columns_repeating<KotorParticle, 3>(
        KotorParticle(position: Vec2(x: 1.0, y: 2.0), velocity: Vec2(x: 0.0, y: 0.0), tag: 6,
                      age: 0))
    let held = core.fixed_columns_repeating<Carrier, 2>(Carrier(owner: core.shared(67), flag: true))
    let maybe: Optional<core.FixedColumns<Carrier, 2>> = .some(held)
    if #size_of(core.FixedColumns<KotorParticle, 3>) != 128 { return 1 }
    if #size_of(Optional<core.FixedColumns<Carrier, 2>>) != #size_of(core.FixedColumns<Carrier, 2>) {
        return 2
    }
    if case .some(_) = maybe {} else { return 3 }
    return rows.count() + 64
}
)yugo");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
    // Two Vec2 columns of 48 bytes, a u8 column of 3 and an Int column of 24: the Vec2 and Int
    // columns first (alignment 8), the u8 column last, 123 bytes rounded to 128.
    const auto& types = c->module.types;
    auto storage = types.named("core.FixedColumns<Main.KotorParticle, 3>");
    REQUIRE(storage);
    const auto& record = types.record(storage);
    REQUIRE(record.fields.size() == 4);
    CHECK(record.column_storage);
    for (size_t k = 0; k < 4; ++k) {
        CAPTURE(k);
        REQUIRE(types[record.fields[k].type].kind == mir::TypeKind::Array);
        CHECK(types.array(record.fields[k].type).count == 3);
    }
    CHECK(record.fields[0].name == "position");
    CHECK(record.fields[2].name == "tag");
    mir::LayoutTable table(types, c->module.target);
    CHECK(table.layout(storage)->size == 128);
    CHECK(table.field_offsets(storage) == std::vector<uint64_t>{0, 48, 120, 96});
    cfg::LayoutQuery<sem::Types, sem::TypeId> semantic(c->semantics.types, c->module.target.layout);
    auto rows = c->semantics.types.named("core.FixedColumns");
    REQUIRE(rows);
    auto carrier = types.named("core.FixedColumns<Main.Carrier, 2>");
    REQUIRE(carrier);
    CHECK(table.niche(carrier));
}

TEST_CASE("rows and fields of fixed columns behave like an array of records", "[columns]") {
    execute_io(std::string(kotor_types) + R"yugo(
func nudge(_ v: inout Vec2) {
    v.x += 1.0
}
func weigh(_ p: KotorParticle) -> Int {
    return p.age + Int(p.tag)
}
func swap_rows<T: core.Columnar & Copyable, const N: Int>(_ c: inout core.FixedColumns<T, N>,
                                                          _ a: Int, _ b: Int) {
    let first = c[a]
    c[a] = c[b]
    c[b] = first
}
func rows_of<T: core.Columnar, const N: Int>(_ c: borrowing core.FixedColumns<T, N>) -> Int {
    return c.count()
}
func main() -> Int {
    let still = Vec2(x: 0.0, y: 0.0)
    let ohrid = KotorParticle(position: Vec2(x: 1.0, y: 2.0), velocity: Vec2(x: 0.5, y: 0.25),
                              tag: 6, age: 1)
    let bitola = KotorParticle(position: Vec2(x: -1.0, y: 0.0), velocity: still, tag: 7, age: 2)
    var swarm = core.fixed_columns([ohrid, bitola, ohrid, bitola])
    for i in 0..<swarm.count() {
        swarm[i].position.x += swarm[i].velocity.x * 2.0
        swarm[i].age += i
    }
    swarm[1].tag = 9
    nudge(&swarm[2].position)
    swap_rows(&swarm, 0, 3)
    let copy = swarm[2]
    swarm[3] = copy
    io.print_line("\(swarm[0]) \(swarm[3].position)")
    var total = 0
    for i in 0..<4 {
        total += weigh(swarm[i])
    }
    let speed = swarm[2].speed()
    let empty = core.fixed_columns_repeating<KotorParticle, 0>(ohrid)
    io.print_line("\(total) \(Int(speed * 4.0)) \(rows_of(swarm)) \(rows_of(empty))")
    return total + 25
}
)yugo",
               {67, "KotorParticle(position: Vec2(x: -1.0, y: 0.0), velocity: Vec2(x: 0.0, "
                    "y: 0.0), tag: 7, age: 5) Vec2(x: 3.0, y: 2.0)\n42 3 4 0\n"});
}

TEST_CASE("loops over fixed columns copy rows or alias them", "[columns]") {
    execute_io(R"yugo(
import core
import io
struct Spark: core.Columnar {
    var x: f64
    var vx: f64
    var tag: Int
}
func main() -> Int {
    var sparks = core.fixed_columns_repeating<Spark, 4>(Spark(x: 1.0, vx: 2.0, tag: 1))
    sparks[3].tag = 10
    for p in inout sparks {
        p.x += p.vx * 0.5
        p.tag += 1
    }
    var total = 0
    for p in borrow sparks {
        total += p.tag
    }
    var xs = 0.0
    for var p in sparks {
        p.x += 1.0
        xs += p.x
    }
    let snapshot = sparks
    outer: for p in inout sparks {
        if p.tag == 11 {
            p = Spark(x: 0.0, vx: 0.0, tag: 5)
            continue outer
        }
        for q in borrow snapshot {
            if q.tag > 20 {
                break outer
            }
        }
        p.tag = 3
    }
    var tags = 0
    for p in borrow sparks {
        tags = tags * 100 + p.tag
    }
    io.print_line("\(total) \(Int(xs)) \(tags)")
    return total + Int(xs) + 38
}
)yugo",
               {67, "17 12 3030305\n"});
}

TEST_CASE("fixed columns destroy each field once, column by column", "[columns]") {
    concurrency_test::execute(R"yugo(
import core
var destroyed: Int = 0
struct Lamp {
    let watts: Int
    deinit { unsafe { destroyed += self.watts } }
}
struct Room: core.Columnar {
    var lamp: Shared<Lamp>
    var area: Int
}
// Every row shares the first lamp until rows 1 and 2 replace theirs: the 7-watt lamp of row 1
// and the shared 20-watt lamp go when the rooms do, the 40-watt lamp with them.
func light() -> Int {
    var rooms = core.fixed_columns_repeating<Room, 3>(
        Room(lamp: core.shared(Lamp(watts: 20)), area: 1))
    rooms[1] = Room(lamp: core.shared(Lamp(watts: 7)), area: 2)
    rooms[2].lamp = core.shared(Lamp(watts: 40))
    unsafe { return destroyed }
}
func main() -> Int {
    if light() != 0 { return 1 }
    unsafe { return destroyed }
}
)yugo");
}

TEST_CASE("fixed columns initialize statics and move between threads", "[columns]") {
    concurrency_test::execute(R"yugo(
import core
struct Cell: core.Columnar {
    var heat: f64
    var count: Int
}
static var grid: core.FixedColumns<Cell, 4> = core.fixed_columns_repeating<Cell, 4>(
    Cell(heat: 0.0, count: 1))
func spread(_ cells: core.FixedColumns<Cell, 4>) -> Int {
    var total = 0
    for p in borrow cells {
        total += p.count
    }
    return total
}
func main() -> Int {
    unsafe {
        grid[2].count = 59
        grid[3].count = 6
    }
    var copy = core.fixed_columns_repeating<Cell, 4>(Cell(heat: 0.0, count: 0))
    unsafe { copy = grid }
    let worker = core.spawn(spread, copy)
    return core.join(consume worker)
}
)yugo");
}

TEST_CASE("borrowed growable rows cache spans across field uses and loop exits",
          "[columns][hl-yugo-003]") {
    execute_io(R"yugo(
import core
struct Bosna {}
struct Ankara: core.Columnar {
    let izmir: u8
    var edirne: Int
    var drina: [Int; 2]
    var nis: Bosna
}
func kotor(_ mostar: inout Int) { mostar += 1 }
func main() -> Int {
    for sarajevo in [0, 1, 67] {
        var belgrade = core.columns<Ankara>(capacity: sarajevo)
        for sofia in 0..<sarajevo {
            belgrade.append(Ankara(izmir: u8(sofia % 2), edirne: sofia,
                                   drina: [sofia, 1], nis: Bosna()))
        }
        plovdiv: for skopje in inout belgrade {
            skopje.nis = Bosna()
            if skopje.izmir == 0 {
                kotor(&skopje.edirne)
                skopje.drina[1] += 2
                continue plovdiv
            }
            for prizren in [0, 1] {
                if prizren == 1 { break }
                skopje.edirne += 2
            }
        }
        var ohrid = 0
        for tetovo in borrow belgrade {
            let trabzon = tetovo
            ohrid += trabzon.edirne
            if trabzon.drina[1] != (if trabzon.izmir == 0 { 3 } else { 1 }) { return 1 }
        }
        if ohrid != sarajevo * (sarajevo - 1) / 2 + (sarajevo + 1) / 2 + 2 * (sarajevo / 2) {
            return 2
        }
    }
    return 67
}
)yugo",
               {67, ""});
}

TEST_CASE("cached row views keep computed owners alive and whole replacements valid",
          "[columns][hl-yugo-003]") {
    execute_io(R"yugo(
import core
var ankara: Int = 0
var edirne: Int = 0
struct Bosna {
    let sarajevo: Int
    deinit { unsafe { edirne += 1 } }
}
struct Izmir: core.Columnar {
    let kotor: Int
    var mostar: Shared<Bosna>
}
func nis() -> core.Columns<Izmir> {
    unsafe { ankara += 1 }
    var sofia = core.columns<Izmir>(capacity: 2)
    for skopje in 0..<2 {
        sofia.append(Izmir(kotor: skopje, mostar: core.shared(Bosna(sarajevo: 67 + skopje))))
    }
    return consume sofia
}
func ohrid() -> Int {
    for prizren in borrow nis() { return prizren.mostar.pointee.sarajevo }
    return 1
}
func plovdiv() -> Int {
    var drina = nis()
    for tetovo in inout drina {
        tetovo = Izmir(kotor: 67, mostar: core.shared(Bosna(sarajevo: 67)))
    }
    for trabzon in borrow drina {
        if trabzon.kotor != 67 || trabzon.mostar.pointee.sarajevo != 67 { return 1 }
    }
    return 0
}
func main() -> Int {
    if ohrid() != 67 { return 1 }
    unsafe { if ankara != 1 || edirne != 2 { return 2 } }
    if plovdiv() != 0 { return 3 }
    unsafe { if ankara != 2 || edirne != 6 { return 4 } }
    return 67
}
)yugo",
               {67, ""});
}

TEST_CASE("cached row views specialize for each generic element layout", "[columns][hl-yugo-003]") {
    execute_io(R"yugo(
import core
struct Bosna<T: Copyable>: core.Columnar { let kotor: T; var edirne: Int }
func sarajevo<T: Copyable>(_ mostar: inout core.Columns<Bosna<T>>) -> Int {
    for nis in inout mostar { nis.edirne += 1 }
    var ohrid = 0
    for drina in borrow mostar {
        let izmir = drina
        ohrid += izmir.edirne
    }
    return ohrid
}
func main() -> Int {
    var ankara = core.columns_repeating<Bosna<u8>>(Bosna<u8>(kotor: 1, edirne: 3), count: 2)
    var belgrade = core.columns_repeating<Bosna<[Int; 2]>>(
        Bosna<[Int; 2]>(kotor: [2, 3], edirne: 4), count: 3)
    return sarajevo(&ankara) + sarajevo(&belgrade) + 44
}
)yugo",
               {67, ""});
}

TEST_CASE("cached row loops retain borrow and field mutability diagnostics",
          "[columns][diagnostics][hl-yugo-003]") {
    struct Bosna {
        const char* source;
        const char* code;
    };
    for (auto izmir :
         {Bosna{"for kotor in inout mostar { mostar.append(Ankara(edirne: 1, nis: 2)); "
                "kotor.nis += 1 }",
                "E0211"},
          Bosna{"for kotor in inout mostar { kotor.edirne = 1 }", "E0206"},
          Bosna{"for kotor in borrow mostar { kotor.nis = 1 }", "E0206"}}) {
        auto sarajevo = compile(
            std::string(
                "import core\nstruct Ankara: core.Columnar { let edirne: Int; var nis: Int }\n"
                "func main() { var mostar = core.columns<Ankara>(capacity: 1)\n"
                "mostar.append(Ankara(edirne: 0, nis: 0))\n") +
            izmir.source + "\n}");
        INFO(sarajevo->diagnostics.render_text(sarajevo->sources));
        auto drina = find_error(*sarajevo, izmir.code);
        REQUIRE(drina);
        CHECK(drina->span.file);
        CHECK(drina->span.begin < drina->span.end);
    }
}

TEST_CASE("cached rows retain arithmetic traps and checked standalone indexing",
          "[columns][hl-yugo-003]") {
    traps(R"yugo(import core
struct Bosna: core.Columnar { var edirne: Int }
func main() {
    var mostar = core.columns_repeating<Bosna>(Bosna(edirne: Int.max_value), count: 1)
    for kotor in inout mostar { kotor.edirne += 1 }
})yugo",
          "overflow");
    traps(R"yugo(import core
struct Bosna: core.Columnar { var edirne: Int }
func main() -> Int {
    let mostar = core.columns_repeating<Bosna>(Bosna(edirne: 67), count: 1)
    for kotor in borrow mostar { if kotor.edirne != 67 { return 1 } }
    return mostar[1].edirne
})yugo",
          "index out of bounds");
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("borrowed row fields use typed span addresses at O0 and O2",
          "[columns][llvm][hl-yugo-003]") {
    auto izmir = compile(R"yugo(import core
struct Bosna: core.Columnar { let nis: Int; var edirne: Int; let kotor: Int }
@inline(.never)
func sarajevo(_ mostar: inout core.Columns<Bosna>, _ drina: Bool) -> Int {
    var ohrid = 0
    for plovdiv in inout mostar {
        if drina { ohrid += plovdiv.kotor }
        ohrid += plovdiv.edirne
        plovdiv.edirne = plovdiv.nis + 1
    }
    return ohrid
}
func main() -> Int {
    var ankara = core.columns_repeating<Bosna>(Bosna(nis: 1, edirne: 2, kotor: 3), count: 2)
    return sarajevo(&ankara, false) + sarajevo(&ankara, true) + 53
})yugo");
    INFO(izmir->diagnostics.render_text(izmir->sources));
    REQUIRE(izmir->ok());
    CHECK(mir::interpret(izmir->module).result == 67);
    for (auto sofia : {0u, 2u}) {
        auto trabzon = concurrency_test::llvm_ir(*izmir, sofia);
        std::string belgrade;
        for (auto nis = trabzon.find("define "); nis != std::string::npos;
             nis = trabzon.find("\ndefine ", nis + 1)) {
            auto kotor = trabzon.find('\n', nis + 1);
            if (trabzon.substr(nis, kotor - nis).find("_Main_sarajevo_") != std::string::npos) {
                belgrade = trabzon.substr(nis, trabzon.find("\n}", kotor) - nis);
                break;
            }
        }
        INFO(belgrade);
        REQUIRE_FALSE(belgrade.empty());
        CHECK(belgrade.find("_core_column_ref_in_range_") == std::string::npos);
        CHECK(belgrade.find("_core_column_mut_in_range_") == std::string::npos);
        CHECK(belgrade.find("getelementptr inbounds") != std::string::npos);
        if (sofia == 2) {
            CHECK(belgrade.find("icmp eq ptr") == std::string::npos);
            CHECK(belgrade.find("icmp ne ptr") == std::string::npos);
        }
        CHECK(concurrency_test::native(*izmir, sofia).exit_code == 67);
    }
}
#endif

TEST_CASE("growable columns append, grow, pop and loop like a buffer of records", "[columns]") {
    execute_io(R"yugo(
import core
import io
struct Spark: core.Columnar, core.Format {
    var x: f64
    var vx: f64
    var tag: u8
}

func total<T: core.Columnar>(_ c: borrowing core.Columns<T>) -> Int {
    return c.count() * 100 + c.capacity()
}
func main() -> Int {
    var sparks = core.columns<Spark>(capacity: 2)
    for i in 0..<10 {
        sparks.append(Spark(x: f64(i), vx: 1.0, tag: u8(i)))
    }
    sparks[3].x += sparks[3].vx * 10.0
    sparks[4].tag = 60
    let row = sparks[3]
    sparks[0] = row
    sparks[1].x = sparks[2].x + sparks[5].vx
    for p in inout sparks {
        p.x += p.vx
    }
    var sum = 0.0
    for p in borrow sparks {
        sum += p.x
    }
    var tags = 0
    for p in sparks {
        tags += Int(p.tag)
    }
    var popped = 0
    if case .some(let last) = sparks.pop() {
        popped = Int(last.tag)
    }
    sparks.truncate(5)
    io.print_line("\(Int(sum)) \(tags) \(popped) \(total(sparks)) \(sparks[0])")
    let listed = core.columns_from([Spark(x: 6.0, vx: 7.0, tag: 1), Spark(x: 0.5, vx: 0.0, tag: 2)])
    sparks.clear()
    let empty = core.columns<Spark>(capacity: 0)
    io.print_line("\(sparks.count()) \(empty.count()) \(listed[1].tag) \(listed[0].x)")
    return Int(listed[0].x * 10.0) + Int(listed[1].tag) + 5
}
)yugo",
               {67, "80 104 9 516 Spark(x: 14.0, vx: 1.0, tag: 3)\n0 0 2 6.0\n"});
}

TEST_CASE("growable columns destroy and move fields with cleanup exactly once", "[columns]") {
    concurrency_test::execute(R"yugo(
import core
var destroyed: Int = 0
struct Lamp {
    let watts: Int
    deinit { unsafe { destroyed += self.watts } }
}
struct Room: core.Columnar {
    var lamp: Shared<Lamp>
    var cables: core.Buffer<Int>
    var area: Int
}
func room(_ watts: Int) -> Room {
    var cables = core.buffer<Int>(capacity: 1)
    cables.append(watts)
    return Room(lamp: core.shared(Lamp(watts: watts)), cables: consume cables, area: 1)
}
func fill() -> Int {
    var rooms = core.columns<Room>(capacity: 1)
    for watts in [1, 2, 4, 8, 16] {
        rooms.append(room(watts))
    }
    rooms[0].area = 3
    rooms[2].lamp = core.shared(Lamp(watts: 32))
    var popped = 0
    if case .some(let last) = rooms.pop() {
        popped = last.cables[0]
    }
    unsafe { if destroyed != 4 + 16 { return 100 } }
    rooms.truncate(2)
    unsafe { if destroyed != 4 + 16 + 32 + 8 { return 101 } }
    return popped + rooms[0].area + rooms[1].cables[0]
}
func main() -> Int {
    let result = fill()
    unsafe { return destroyed - 60 + result + 43 }
}
)yugo");
}

TEST_CASE("growable columns give rows back when their allocator fails", "[columns]") {
    concurrency_test::execute(R"yugo(
import core
struct Cell: core.Columnar {
    var heat: f64
    var count: Int
}
func main() -> Int {
    let arena = core.arena(capacity: 512)
    let allocator = core.arena_allocator(arena)
    guard case .some(var cells) = core.try_columns<Cell>(capacity: 4, allocator: allocator) else {
        return 1
    }
    var appended = 0
    for i in 0..<1000 {
        switch cells.try_append(Cell(heat: 0.5, count: i)) {
        case .ok(_): appended += 1
        case .err(let back):
            if back.count != i || back.heat != 0.5 { return 2 }
            if cells.count() != appended { return 3 }
            return appended + 67 - cells.count()
        }
    }
    return 4
}
)yugo");
}

TEST_CASE("growable columns repeat a row and resize column by column", "[columns]") {
    execute_io(R"yugo(
import core
import io
var released: Int = 0
struct Lamp {
    let watts: Int
    deinit { unsafe { released = released * 10 + self.watts } }
}
// Bitwise columns on both sides of an owning one.
struct Han: core.Columnar {
    var area: Int
    var lamp: Shared<Lamp>
    var tag: u8
    let heat: f64
}
struct Pixel: core.Columnar {
    var x: i32
    var shade: u8
}
func han(_ area: Int, _ watts: Int) -> Han {
    return Han(area: area, lamp: core.shared(Lamp(watts: watts)), tag: 9, heat: 0.5)
}
func watts(_ hans: borrowing core.Columns<Han>) -> Int {
    var sum = 0
    for h in borrow hans {
        sum += h.lamp.pointee.watts * h.area
    }
    return sum
}
func copies<T: core.Columnar & Copyable>(_ row: T) -> Int {
    return core.columns_repeating<T>(row, count: 4).count()
}
func pixels() -> Int {
    // 67 rows: one store, doubling copies of 1, 2, 4, 8, 16 and 32 rows, then a remainder of 3.
    var bitola = core.columns_repeating<Pixel>(Pixel(x: -7, shade: 200), count: 67)
    var sum = 0
    for p in bitola {
        sum += Int(p.x) + Int(p.shade)
    }
    if bitola.capacity() != 67 { return 1 }
    // Past twice the capacity: room for exactly 140, the old rows moved, the new ones filled.
    if !core.try_resize_columns<Pixel>(&bitola, count: 140, fill: Pixel(x: 2, shade: 1)) {
        return 2
    }
    if bitola.capacity() != 140 || bitola[66].shade != 200 || bitola[67].x != 2 { return 3 }
    sum += Int(bitola[139].x)
    if !core.try_resize_columns<Pixel>(&bitola, count: 3, fill: Pixel(x: 0, shade: 0)) {
        return 4
    }
    if core.try_resize_columns<Pixel>(&bitola, count: -1, fill: Pixel(x: 0, shade: 0)) {
        return 5
    }
    io.print_line("\(sum) \(bitola.count()) \(bitola.capacity()) \(copies(Pixel(x: 1, shade: 1)))")
    return 0
}
func lamps() -> Int {
    var hans = core.columns_repeating<Han>(han(3, 1), count: 5)
    // Each row holds its own copy of the lamp; the argument's is gone with the call.
    if !core.try_resize_columns<Han>(&hans, count: 7, fill: han(4, 2)) { return 10 }
    unsafe { if released != 0 { return 11 } }
    let before = watts(hans)
    hans[6].lamp = core.shared(Lamp(watts: 3))
    unsafe { if released != 0 { return 12 } }
    // Rows go last first: row 6's lamp, then row 5's, the last copy of the second lamp.
    hans.truncate(5)
    unsafe { if released != 32 { return 13 } }
    if !core.try_resize_columns<Han>(&hans, count: 0, fill: han(0, 4)) { return 14 }
    unsafe { if released != 3214 { return 15 } }
    let empty = core.columns_repeating<Han>(han(0, 5), count: 0)
    io.print_line("\(before) \(hans.count()) \(empty.count()) \(copies(han(0, 6)))")
    return 0
}
func allocation() -> Int {
    let arena = core.arena(capacity: 512)
    let small = core.arena_allocator(arena)
    var failures = 0
    if case .none = core.try_columns_repeating<Pixel>(Pixel(x: 1, shade: 1), count: 1000,
                                                       allocator: small) {
        failures += 1
    }
    if case .none = core.try_columns_repeating<Pixel>(Pixel(x: 1, shade: 1), count: -1,
                                                       allocator: small) {
        failures += 1
    }
    guard case .some(var few) = core.try_columns_repeating<Pixel>(Pixel(x: 6, shade: 7),
                                                                   count: 2, allocator: small)
    else {
        return 20
    }
    // Growing past the arena fails and leaves the rows as they were.
    if core.try_resize_columns<Pixel>(&few, count: 1000, fill: Pixel(x: 0, shade: 0)) {
        return 21
    }
    io.print_line("\(failures) \(few.count()) \(few[1].x) \(few[1].shade)")
    return 0
}
func main() -> Int {
    let first = pixels()
    if first != 0 { return first }
    let second = lamps()
    if second != 0 { return second }
    // The empty collection's row and copies' four rows took the last two lamps.
    unsafe { if released != 321456 { return 30 } }
    let third = allocation()
    if third != 0 { return third }
    return 67
}
)yugo",
               {67, "12933 3 140 4\n31 0 0 4\n2 2 6 7\n"});
}

TEST_CASE("row indexes are checked", "[columns]") {
    traps(R"yugo(
import core
struct Bay: core.Columnar {
    var depth: Int
}
func at(_ i: Int) -> Int {
    let bays = core.fixed_columns_repeating<Bay, 3>(Bay(depth: 67))
    return bays[i].depth
}
func main() -> Int { return at(3) }
)yugo",
          "index out of bounds");
}

TEST_CASE("growable row indexes are checked", "[columns]") {
    traps(R"yugo(
import core
struct Bay: core.Columnar {
    var depth: Int
}
func at(_ i: Int) -> Int {
    var bays = core.columns<Bay>(capacity: 4)
    bays.append(Bay(depth: 67))
    return bays[i].depth
}
func main() -> Int { return at(1) }
)yugo",
          "index out of bounds");
}

TEST_CASE("Columnar types and rows are checked", "[columns][diagnostics]") {
    struct Case {
        std::string source, code, message;
    };
    std::vector<Case> cases{
        {"struct Lamp: core.Columnar { var a: Int }\nfunc f<T: core.Columnar & Copyable>(_ c: "
         "borrowing core.Columns<T>) -> Int { let row = c[0]\n return 0 }",
         "E0362", "needs a concrete element type"},
        {"struct Lamp: core.Columnar { var a: Int }\nfunc f() { var c = "
         "core.columns<Lamp>(capacity: 1)\n c.append(Lamp(a: 1))\n let r = borrow c[0].a\n "
         "c.append(Lamp(a: 2))\n print(r.pointee) }",
         "E0211", ""},
        {"struct Lamp: core.Columnar { var a: Int }\nfunc keep(_ c: inout core.Columns<Lamp>, _ "
         "a: inout Int) {}\nfunc f() { var c = core.columns<Lamp>(capacity: 1)\n "
         "c.append(Lamp(a: 1))\n keep(&c, &c[0].a) }",
         "E0211", ""},
        {"struct Lamp: core.Columnar { var a: Int\n deinit {} }", "E0361", "has no deinit"},
        {"enum Lamp: core.Columnar { case on }", "E0361", "only structs"},
        {"@repr(\"C\") struct Lamp: core.Columnar { var a: Int }", "E0361",
         "representation contract"},
        {"@repr(ordered) struct Lamp: core.Columnar { var a: Int }", "E0361",
         "representation contract"},
        {"struct Lamp: core.Columnar {}", "E0361", "at least one field"},
        {"scoped struct Lamp: core.Columnar { let v: ReadSpan<Int> }", "E0217", "scoped"},
        {"struct Lamp { var a: Int }\nextension Lamp: core.Columnar {}", "E0251",
         "belongs in the type's declaration"},
        {"@columns struct Lamp { var a: Int }", "E0102", "reserved for the core module"},
        {"struct Lamp: core.Columnar { var a: Int }\nfunc change(_ l: inout Lamp) {}\nfunc f() "
         "{ var c = core.fixed_columns_repeating<Lamp, 2>(Lamp(a: 1))\n change(&c[0]) }",
         "E0362", "an inout argument needs a row's address"},
        {"struct Lamp: core.Columnar { var a: Int\n mutating func bump() { self.a += 1 } }\nfunc "
         "f() { var c = core.fixed_columns_repeating<Lamp, 2>(Lamp(a: 1))\n c[0].bump() }",
         "E0362", "a mutating method needs a row's address"},
        {"struct Lamp: core.Columnar, core.Add { var a: Int\n static func +(_ l: Lamp, _ r: "
         "Lamp) -> Lamp { return l } }\nfunc f() { var c = "
         "core.fixed_columns_repeating<Lamp, 2>(Lamp(a: 1))\n c[0] += Lamp(a: 2) }",
         "E0362", "assigned whole only with '='"},
        {"struct Lamp: core.Columnar { var a: Int }\nfunc f() { let c = "
         "core.fixed_columns_repeating<Lamp, 2>(Lamp(a: 1))\n c[0].a = 2 }",
         "E0206", "mutable storage"},
        {"struct Lamp: core.Columnar { var a: Int }\nfunc f<T: core.Columnar>(_ c: "
         "core.FixedColumns<T, 2>) -> Int { return c[0].a }",
         "E0201", ""},
        {"struct Lamp: core.Columnar { var a: Int }\nfunc change(_ l: inout Lamp) {}\nfunc f() "
         "{ var c = core.fixed_columns_repeating<Lamp, 2>(Lamp(a: 1))\n for p in inout c { "
         "change(&p) } }",
         "E0362", "an inout argument needs a row's address"},
        {"struct Lamp: core.Columnar { var a: Int }\nfunc f() -> Int { var c = "
         "core.fixed_columns_repeating<Lamp, 2>(Lamp(a: 1))\n var t = 0\n for p in inout c { "
         "let g = { [p] () -> Int in return p.a }\n t += g() }\n return t }",
         "E0362", "a closure cannot capture 'p'"},
        {"struct Lamp: core.Columnar { var a: Int }\nfunc f() { let c = "
         "core.fixed_columns_repeating<Lamp, 2>(Lamp(a: 1))\n for p in borrow c { p.a = 2 } }",
         "E0206", "mutable storage"},
        {"struct Lamp: core.Columnar { var a: Int }\nfunc f() { let c = "
         "core.fixed_columns_repeating<Lamp, 2>(Lamp(a: 1))\n for p in consume c { } }",
         "E0258", "copied, borrowed or mutable iteration"},
        {"struct Lamp: core.Columnar { var a: Int\n var b: Int }\nfunc f() { var c = "
         "core.fixed_columns_repeating<Lamp, 2>(Lamp(a: 1, b: 2))\n for (x, y) in inout c { } }",
         "E0362", "binds one name to each row"},
        {"struct Lamp: core.Columnar { var a: Int }\nfunc f() { var c = "
         "core.fixed_columns_repeating<Lamp, 2>(Lamp(a: 1))\n for p in inout c { c[0].a = 5\n "
         "p.a = 1 } }",
         "E0211", ""},
    };
    for (const auto& ohrid : cases) {
        INFO(ohrid.source);
        auto c = compile("import core\n" + ohrid.source + "\nfunc main() -> Int { return 0 }\n");
        auto diagnostic = find_error(*c, ohrid.code);
        REQUIRE(diagnostic);
        CHECK(diagnostic->message.find(ohrid.message) != std::string::npos);
    }
}

TEST_CASE("a row of a noncopyable element is never read whole", "[columns][diagnostics]") {
    auto codes = error_codes(R"yugo(
import core
struct Shelf: core.Columnar {
    var items: core.Buffer<Int>
    var label: Int
}
func label(_ c: borrowing core.FixedColumns<Shelf, 2>) -> Int {
    return c[1].label
}
func whole(_ c: borrowing core.FixedColumns<Shelf, 2>) -> Int {
    let shelf = c[0]
    return shelf.label
}
func main() -> Int { return 0 }
)yugo");
    CHECK(codes == std::vector<std::string>{"E0362"});
}

TEST_CASE("column views give one span per field of fixed and growable columns",
          "[columns][views]") {
    execute_io(R"yugo(
import core
import io
struct Spark: core.Columnar {
    var x: f64
    var vx: f64
    let tag: u8
}
func sum(_ values: ReadSpan<f64>) -> f64 {
    var total = 0.0
    for v in values {
        total += v
    }
    return total
}
func ohrid_lift(_ g: inout core.Columns<Spark>) -> core.ColumnsWrite<Spark> from g {
    return g.mutable_columns()
}
func spread(_ v: borrowing core.ColumnsWrite<Spark>, _ by: f64) {
    for (x, vx) in (inout v.x).zip(v.vx) {
        *x += vx * by
    }
}
func main() -> Int {
    var fixed = core.fixed_columns_repeating<Spark, 4>(Spark(x: 1.0, vx: 2.0, tag: 3))
    let fw = fixed.mutable_columns()
    for i in 0..<fw.x.count {
        fw.x[i] = fw.x[i] + fw.vx[i] * f64(i)
    }
    let fixed_sum = sum(fixed.columns().x)
    var g = core.columns<Spark>(capacity: 2)
    for i in 0..<5 {
        g.append(Spark(x: f64(i), vx: 1.0, tag: u8(i)))
    }
    let r = g.columns()
    var tags = 0
    for t in r.tag {
        tags += Int(t)
    }
    let before = sum(r.x)
    let w = ohrid_lift(&g)
    spread(w, 10.0)
    for x in inout w.vx {
        *x *= 2.0
    }
    extent n(count: w.x.count) {
        let x = n.mutable_view(&w.x)
        let vx = n.view(w.vx)
        for i in n.indices() {
            x[i] += vx[i]
        }
    }
    let after = sum(g.columns().x)
    io.print_line("\(Int(fixed_sum)) \(tags) \(Int(before)) \(Int(after)) \(g[4].vx) \(g.columns().tag.count)")
    return Int(after) - 3
}
)yugo",
               {67, "16 10 10 70 2.0 5\n"});
}

TEST_CASE("column views borrow their collection and are made only by it",
          "[columns][views][diagnostics]") {
    struct Case {
        std::string source, code, message;
    };
    const std::string spark = "struct Spark: core.Columnar { var x: f64\n var vx: f64\n let tag: "
                              "u8 }\n";
    std::vector<Case> cases{
        {"func f() { var xs: [f64; 2] = [1.0, 2.0]\n var ys: [f64; 2] = [1.0, 2.0]\n let ts: "
         "[u8; 2] = [1, 2]\n let v = core.ColumnsWrite<Spark>(x: core.write_span(&xs), vx: "
         "core.write_span(&ys), tag: core.read_span(ts))\n v.x[0] = 6.7 }",
         "E0363", "made by columns() or mutable_columns()"},
        {"func f() -> f64 { var g = core.columns<Spark>(capacity: 2)\n let r = g.columns()\n "
         "g.append(Spark(x: 1.0, vx: 2.0, tag: 3))\n return r.x[0] }",
         "E0211", ""},
        {"func f() -> f64 { var g = core.columns<Spark>(capacity: 2)\n let w = "
         "g.mutable_columns()\n w.x[0] = 1.0\n let y = g[0].vx\n w.x[1] = y\n return y }",
         "E0211", ""},
        {"func f() { var g = core.fixed_columns_repeating<Spark, 2>(Spark(x: 1.0, vx: 2.0, "
         "tag: 3))\n let w = g.mutable_columns()\n let w2 = g.mutable_columns()\n w.x[0] = "
         "w2.vx[0] }",
         "E0211", ""},
        {"func f() { var g = core.columns<Spark>(capacity: 2)\n let w = g.mutable_columns()\n "
         "w.tag[0] = 1 }",
         "E0206", "mutable storage"},
        {"func f() -> f64 { let g = core.fixed_columns_repeating<Spark, 2>(Spark(x: 1.0, vx: "
         "2.0, tag: 3))\n let w = g.mutable_columns()\n return w.x[0] }",
         "E0206", ""},
    };
    for (const auto& izmir : cases) {
        INFO(izmir.source);
        auto c =
            compile("import core\n" + spark + izmir.source + "\nfunc main() -> Int { return 0 }\n");
        INFO(c->diagnostics.render_text(c->sources));
        auto diagnostic = find_error(*c, izmir.code);
        REQUIRE(diagnostic);
        CHECK(diagnostic->message.find(izmir.message) != std::string::npos);
    }
}

TEST_CASE("a column view keeps its element's private fields private", "[columns][views]") {
    CompileOptions options;
    options.load_module = [](std::string_view name) -> ModuleLoadResult {
        if (name == "lamba") {
            return {{{"lamba.yugo", R"yugo(import core
public struct Lamba: core.Columnar {
    public var light: Int
    private var secret: Int
    public static func make(light: Int) -> Self { return Self(light: light, secret: 60) }
}
)yugo"}},
                    {}};
        }
        return collection_test::library(name);
    };
    auto view = [&](const std::string& field) {
        return compile_for_host(
            {{"main.yugo",
              "import core\nimport lamba\nfunc main() -> Int { var c = "
              "core.fixed_columns_repeating<lamba.Lamba, 2>(lamba.Lamba.make(light: 7))\n "
              "let v = c.columns()\n return v." +
                  field + "[1] + 60 }"}},
            options);
    };
    auto sarajevo = view("light");
    INFO(sarajevo->diagnostics.render_text(sarajevo->sources));
    REQUIRE(sarajevo->ok());
    CHECK(mir::interpret(sarajevo->module).result == 67);
    auto mostar = view("secret");
    REQUIRE_FALSE(mostar->ok());
    CHECK(mostar->diagnostics.render_text(mostar->sources).find("private") != std::string::npos);
}

TEST_CASE("device code rejects fixed columns", "[columns][gpu][diagnostics]") {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.target.triple = "arm64-macos";
    auto c = compile_for_host({{"balkan-gpu.yugo", R"yugo(
import core
import gpu
struct Lamp: core.Columnar {
    var a: f32
}
func brightest() -> f32 {
    let lamps = core.fixed_columns_repeating<Lamp, 2>(Lamp(a: 6.7))
    return lamps[1].a
}
@kernel
func kotor(_ t: gpu.ThreadInfo, _ y: gpu.GridWrite<f32>) {
    y.write(t.global_index, brightest())
}
func main() {}
)yugo"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(find_error(*c, "E0603"));
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("a loop over one field vectorizes over its column alone", "[columns][llvm]") {
    auto c = compile(R"yugo(
import core
struct Spark: core.Columnar {
    var x: f64
    var vx: f64
    var color: u32
    var age: f32
}
@inline(.never)
func ohrid_drift(_ sparks: inout core.FixedColumns<Spark, 4096>, _ dt: f64) {
    for i in 0..<4096 {
        sparks[i].x += sparks[i].vx * dt
    }
}
func main() -> Int {
    var sparks = core.fixed_columns_repeating<Spark, 4096>(Spark(x: 0.0, vx: 1.0, color: 6, age: 7.0))
    ohrid_drift(&sparks, 0.5)
    return Int(sparks[67].x) + 67
}
)yugo",
                     true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto ir = concurrency_test::llvm_ir(*c, 2);
    auto begin = ir.find("Main_ohrid_drift_");
    REQUIRE(begin != std::string::npos);
    auto body = ir.substr(begin, ir.find("\n}\n", begin) - begin);
    INFO(body);
    CHECK(body.find("vector.body") != std::string::npos);
    CHECK(body.find("x double>") != std::string::npos);
    CHECK(body.find("i64 32768") != std::string::npos);
    CHECK(body.find("65536") == std::string::npos);
    CHECK(body.find("81920") == std::string::npos);
}
#endif

#ifdef YUGO_HAS_LLVM
TEST_CASE("a loop over growable columns vectorizes without index checks", "[columns][llvm]") {
    auto c = compile(R"yugo(
import core
struct Spark: core.Columnar {
    var x: f64
    var vx: f64
    var color: u32
}
@inline(.never)
func ohrid_drift(_ sparks: inout core.Columns<Spark>, _ dt: f64) {
    for p in inout sparks {
        p.x += p.vx * dt
    }
}
func main() -> Int {
    var sparks = core.columns<Spark>(capacity: 67)
    for i in 0..<67 {
        sparks.append(Spark(x: 0.0, vx: f64(i), color: 6))
    }
    ohrid_drift(&sparks, 1.0)
    return Int(sparks[66].x) + 1
}
)yugo",
                     true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto ir = concurrency_test::llvm_ir(*c, 2);
    auto begin = ir.find("Main_ohrid_drift_");
    REQUIRE(begin != std::string::npos);
    auto body = ir.substr(begin, ir.find("\n}\n", begin) - begin);
    INFO(body);
    CHECK(body.find("vector.body") != std::string::npos);
    CHECK(body.find("index out of bounds") == std::string::npos);
    CHECK(mir::interpret(c->module).result == 67);
}
#endif

#ifdef YUGO_HAS_LLVM
TEST_CASE("growable columns keep each column's start", "[columns][llvm]") {
    auto c = compile(R"yugo(
import core
struct Kervan: core.Columnar {
    var pc: u64
    var mode: u8
    var image: Optional<core.Array<u8>>
    var count: Int
    var single: Bool
    var last_use: u64
}
func main() -> Int {
    var sarajevo = core.columns_repeating<Kervan>(
        Kervan(pc: 1, mode: 2, image: .none, count: 3, single: false, last_use: 4), count: 8)
    sarajevo.append(Kervan(pc: 5, mode: 6, image: .none, count: 7, single: true, last_use: 8))
    sarajevo.reserve(64)
    if case .some(let last) = sarajevo.pop() {
        sarajevo[0].count = last.count
    }
    let first = sarajevo[0]
    if !core.try_resize_columns<Kervan>(&sarajevo, count: 12, fill: first) { return 1 }
    sarajevo.truncate(2)
    return sarajevo[0].count + Int(sarajevo[1].last_use) + 56
}
)yugo",
                     true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
    auto ir = concurrency_test::llvm_ir(*c, 0);
    CHECK(ir.find("column_offset") == std::string::npos);
    CHECK(ir.find("_core_column_starts_") != std::string::npos);
    size_t checked = 0;
    for (std::string_view operation :
         {"core_Columns_try_append_", "core_Columns_pop_", "core_Columns_truncate_",
          "core_Columns_try_reserve_", "core_try_resize_columns_", "core_fill_column_",
          "core_column_ref_", "core_column_mut_"}) {
        for (auto begin = ir.find("define "); begin != std::string::npos;
             begin = ir.find("\ndefine ", begin + 1)) {
            auto header = ir.substr(begin, ir.find('\n', begin + 1) - begin);
            if (header.find(operation) == std::string::npos) {
                continue;
            }
            auto body = ir.substr(begin, ir.find("\n}\n", begin) - begin);
            INFO(body);
            CHECK(body.find("next_column") == std::string::npos);
            ++checked;
        }
    }
    CHECK(checked >= 6);
}
#endif

#ifdef YUGO_HAS_LLVM
TEST_CASE("an extent over a growable view's columns vectorizes without index checks",
          "[columns][views][llvm]") {
    auto c = compile(R"yugo(
import core
struct Spark: core.Columnar {
    var x: f32
    var vx: f32
    var id: u64
}
@inline(.never)
func bosphorus_drift(_ g: inout core.Columns<Spark>, _ dt: f32) {
    let v = g.mutable_columns()
    extent n(count: v.x.count) {
        let x = n.mutable_view(&v.x)
        let vx = n.view(v.vx)
        for i in n.indices() {
            x[i] += vx[i] * dt
        }
    }
}
func main() -> Int {
    var g = core.columns<Spark>(capacity: 4)
    for i in 0..<67 {
        g.append(Spark(x: 0.0, vx: f32(i), id: u64(i)))
    }
    bosphorus_drift(&g, 1.0)
    return Int(g[66].x) + 1
}
)yugo",
                     true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto ir = concurrency_test::llvm_ir(*c, 2);
    auto begin = ir.find("Main_bosphorus_drift_");
    REQUIRE(begin != std::string::npos);
    auto body = ir.substr(begin, ir.find("\n}\n", begin) - begin);
    INFO(body);
    CHECK(body.find("vector.body") != std::string::npos);
    CHECK(body.find("_yugo_rt_trap") == std::string::npos);
    CHECK(mir::interpret(c->module).result == 67);
}
#endif

#ifdef YUGO_TEST_Z3
TEST_CASE("verified column views preserve their sibling columns",
          "[columns][verification][solver]") {
    const std::string source = R"yugo(
import core
import builtin

struct Kula: core.Columnar {
    var height: Int
    var width: Int
}

@verify func mostar_fill(_ view: core.ColumnsWrite<Kula>)
    modifies view.height
    ensures forall (j: MathInt) {
        0 <= j && j < MathInt(view.height.count) ==> view.height[j] == 67
    }
    ensures snapshot(view.width) == old(snapshot(view.width))
{
    extent n of (inout view.height, inout view.width) {
        var k = 0
        while k < n.count
            invariant 0 <= k && k <= n.count
            invariant forall (j: MathInt) { 0 <= j && j < MathInt(k) ==> view.height[j] == 67 }
            decreases MathInt(n.count) - MathInt(k)
        {
            guard let i = n.index(k) else { builtin.trap("invalid index") }
            view.height[i] = 67
            k += 1
        }
    }
}

@verify func skopje_fill(_ view: core.ColumnsWrite<Kula>)
    modifies view.height
    ensures forall (j: MathInt) {
        0 <= j && j < MathInt(view.height.count) ==> view.height[j] == 67
    }
    ensures snapshot(view.width) == old(snapshot(view.width))
{
    mostar_fill(consume view)
}

@verify func plovdiv_replace(_ rows: inout core.FixedColumns<Kula, 2>, _ izmir: Kula)
    modifies rows
    ensures rows[0].height == izmir.height && rows[0].width == izmir.width
    ensures rows[1].height == old(rows[1].height) && rows[1].width == old(rows[1].width)
{
    rows[0] = izmir
}

func main() -> Int {
    var rows = core.fixed_columns_repeating<Kula, 2>(Kula(height: 0, width: 7))
    let view = rows.mutable_columns()
    mostar_fill(consume view)
    if rows[0].width != 7 || rows[1].width != 7 { return 1 }
    var sarajevo = core.columns_from([Kula(height: 0, width: 7)])
    let growable = sarajevo.mutable_columns()
    skopje_fill(consume growable)
    if sarajevo[0].height != 67 || sarajevo[0].width != 7 { return 1 }
    return rows[1].height
}
)yugo";
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    auto c = compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    const auto& report = verify(*c, options);
    INFO(verification_json(report, c->sources));
    REQUIRE(report.ok());
    concurrency_test::execute(source);

    const auto write = source.find("view.height[i] = 67");
    REQUIRE(write != std::string::npos);
    auto mutated = source;
    mutated.insert(write, "view.width[i] = 67\n            ");
    auto wrong = compile(mutated);
    INFO(wrong->diagnostics.render_text(wrong->sources));
    REQUIRE(wrong->ok());
    const auto& failed = verify(*wrong, options);
    INFO(verification_json(failed, wrong->sources));
    bool found = false;
    for (const auto& function : failed.functions) {
        if (function.name == "Main.mostar_fill") {
            for (const auto& obligation : function.obligations) {
                found |=
                    obligation.kind == "frame" && obligation.status == VerificationStatus::Unproven;
            }
        }
    }
    CHECK(found);
}

TEST_CASE("verified fixed-column views share storage with rows",
          "[columns][verification][solver]") {
    const std::string source = R"yugo(
import core

struct Edirne: core.Columnar {
    var height: Int
    var width: Int
}

@verify func plovdiv_read(_ rows: borrowing core.FixedColumns<Edirne, 2>) -> Int
    ensures result == rows[1].width
{
    let view = rows.columns()
    proof { assert(snapshot(view.width)[1] == rows[1].width) }
    return view.width[1]
}

@verify func kotor_fill(_ rows: inout core.FixedColumns<Edirne, 2>)
    modifies rows
    ensures rows[0].height == 67 && rows[1].height == 67
    ensures rows[0].width == old(rows[0].width) && rows[1].width == old(rows[1].width)
{
    let count = rows.count()
    let view = rows.mutable_columns()
    for i in 0..<count
        invariant forall (j: MathInt) { 0 <= j && j < MathInt(i) ==> view.height[j] == 67 }
    {
        view.height[i] = 67
    }
}

@verify func sarajevo_set(_ view: core.ColumnsWrite<Edirne>)
    requires view.height.count == 2
    modifies view.height
    ensures view.height[1] == 67
{
    view.height[1] = 67
}

@verify func izmir_set(_ rows: inout core.FixedColumns<Edirne, 2>)
    modifies rows
    ensures rows[1].height == 67
    ensures rows[1].width == old(rows[1].width)
{
    sarajevo_set(rows.mutable_columns())
}

func main() -> Int {
    var rows = core.fixed_columns_repeating<Edirne, 2>(Edirne(height: 0, width: 7))
    izmir_set(&rows)
    if rows[1].height != 67 { return 1 }
    kotor_fill(&rows)
    if plovdiv_read(rows) != 7 { return 1 }
    return rows[0].height
}
)yugo";
    auto c = compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    const auto& report = verify(*c, options);
    INFO(verification_json(report, c->sources));
    REQUIRE(report.ok());
    concurrency_test::execute(source);

    auto mutated = source;
    const std::string call = "sarajevo_set(rows.mutable_columns())";
    const auto write = mutated.find(call);
    REQUIRE(write != std::string::npos);
    mutated.replace(write, call.size(),
                    "let view = rows.mutable_columns()\n"
                    "    view.height[1] = 67\n"
                    "    view.width[1] = 67");
    auto wrong = compile(mutated);
    INFO(wrong->diagnostics.render_text(wrong->sources));
    REQUIRE(wrong->ok());
    options.only = {"Main.izmir_set"};
    const auto& failed = verify(*wrong, options);
    INFO(verification_json(failed, wrong->sources));
    auto fill = std::find_if(failed.functions.begin(), failed.functions.end(),
                             [](const auto& f) { return f.name == "Main.izmir_set"; });
    REQUIRE(fill != failed.functions.end());
    CHECK(std::ranges::any_of(fill->obligations, [](const auto& obligation) {
        return obligation.kind == "postcondition" &&
               obligation.status == VerificationStatus::Unproven;
    }));
}

TEST_CASE("verified growable columns preserve rows across allocation and views",
          "[columns][verification][solver]") {
    const std::string source = R"yugo(
import core

struct Edirne: core.Columnar {
    var height: Int
    var width: Int
}

@verify func sarajevo_read(_ rows: borrowing core.Columns<Edirne>, _ at: Int) -> Int
    requires 0 <= at && at < rows.count
    ensures result == rows[at].width
{
    let view = rows.columns()
    proof { assert(snapshot(view.width)[at] == rows[at].width) }
    return view.width[at]
}

@verify func izmir_replace(_ rows: inout core.Columns<Edirne>, _ at: Int, _ row: Edirne)
    requires 0 <= at && at < rows.count
    modifies rows
    ensures rows.count == old(rows.count) && rows.capacity == old(rows.capacity)
    ensures rows[at].height == row.height && rows[at].width == row.width
{
    rows[at] = row
}

@verify func kotor_fill(_ rows: inout core.Columns<Edirne>)
    modifies rows
    ensures rows.count == old(rows.count) && rows.capacity == old(rows.capacity)
    ensures forall (j: MathInt) {
        0 <= j && j < MathInt(rows.count) ==>
            rows[j].height == 67 && rows[j].width == old(rows[j].width)
    }
{
    let count = rows.count()
    let view = rows.mutable_columns()
    for i in 0..<count
        invariant forall (j: MathInt) { 0 <= j && j < MathInt(i) ==> view.height[j] == 67 }
    {
        view.height[i] = 67
    }
}

@verify func sofia_append(_ rows: inout core.Columns<Edirne>, _ row: Edirne) -> Result<(), Edirne>
    modifies rows
    ensures rows.count >= old(rows.count) && rows.capacity >= old(rows.capacity)
    ensures rows.count == old(rows.count) ==> result == .err(row) &&
        rows.capacity == old(rows.capacity)
    ensures rows.count > old(rows.count) ==> result == .ok(()) &&
        MathInt(rows.count) == MathInt(old(rows.count)) + 1 &&
        rows[old(rows.count)].height == row.height &&
        rows[old(rows.count)].width == row.width
    ensures forall (j: MathInt) {
        0 <= j && j < MathInt(old(rows.count)) ==>
            rows[j].height == old(rows[j].height) && rows[j].width == old(rows[j].width)
    }
    ensures old(rows.count) < old(rows.capacity) ==> result == .ok(())
{
    return rows.try_append(row)
}

@verify func plovdiv_reserve(_ rows: inout core.Columns<Edirne>, _ minimum: Int) -> Bool
    modifies rows
    ensures rows.count == old(rows.count)
    ensures snapshot(rows) == old(snapshot(rows))
    ensures result ==> rows.capacity >= minimum
    ensures !result ==> rows.capacity == old(rows.capacity)
{
    return rows.try_reserve(minimum)
}

@verify func ruse_roundtrip(_ allocator: borrowing Allocator, _ requested: Int) -> Int
    requires 1 <= requested
    ensures result == 0 || result == 67
{
    guard case .some(var rows) = core.try_columns<Edirne>(capacity: requested, allocator: allocator) else {
        return 0
    }
    proof { assert(rows.count == 0 && rows.capacity == requested) }
    rows.append(Edirne(height: 67, width: 7))
    guard let last = rows.pop() else { return 1 }
    proof { assert(rows.count == 0 && rows.capacity == requested) }
    rows.clear()
    return last.height
}

@verify func mostar_negative(_ allocator: borrowing Allocator) -> Bool
    ensures result
{
    if case .some(let _unused) = core.try_columns<Edirne>(capacity: -1, allocator: allocator) {
        return false
    }
    return true
}

func nis_allocation_failure() -> Bool {
    let arena = core.arena(capacity: 512)
    let allocator = core.arena_allocator(arena)
    guard case .some(var rows) = core.try_columns<Edirne>(capacity: 4, allocator: allocator)
    else { return false }
    for i in 0..<100 {
        let before_count = rows.count()
        let before_capacity = rows.capacity()
        if case .err(let returned) = sofia_append(&rows, Edirne(height: i, width: 67)) {
            return returned.height == i && returned.width == 67 &&
                rows.count() == before_count && rows.capacity() == before_capacity
        }
    }
    return false
}

func main() -> Int {
    let allocator = core.allocator()
    if !nis_allocation_failure() { return 7 }
    guard case .none = core.try_columns<Edirne>(capacity: 1152921504606846975, allocator: allocator)
    else { return 1 }
    if !mostar_negative(allocator) { return 2 }
    if ruse_roundtrip(allocator, 2) != 67 { return 3 }
    var rows = core.columns_from([Edirne(height: 0, width: 7), Edirne(height: 1, width: 10)])
    izmir_replace(&rows, 0, Edirne(height: 2, width: 7))
    if !plovdiv_reserve(&rows, 4) { return 4 }
    if case .err(_) = sofia_append(&rows, Edirne(height: 3, width: 13)) { return 5 }
    kotor_fill(&rows)
    if sarajevo_read(rows, 1) != 10 || rows.capacity() != 4 { return 6 }
    return rows[2].height
}
)yugo";
    auto c = compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    const auto& report = verify(*c, options);
    INFO(verification_json(report, c->sources));
    REQUIRE(report.ok());
    concurrency_test::execute(source);

    auto mutated = source;
    constexpr std::string_view append = "return rows.try_append(row)";
    const auto call = mutated.find(append);
    REQUIRE(call != std::string::npos);
    mutated.replace(call, append.size(), "return .err(row)");
    auto wrong = compile(mutated);
    INFO(wrong->diagnostics.render_text(wrong->sources));
    REQUIRE(wrong->ok());
    options.only = {"Main.sofia_append"};
    const auto& failed = verify(*wrong, options);
    INFO(verification_json(failed, wrong->sources));
    REQUIRE(failed.functions.size() == 1);
    CHECK(failed.functions[0].status == VerificationStatus::Unproven);
}
#endif

TEST_CASE("every FixedColumns instance keeps a column per field", "[columns]") {
    concurrency_test::execute(R"(import core
struct Spark: core.Columnar {
    var x: Int
    var vx: Int
    let tag: u8
}
func main() -> Int {
    var total = 0
    total += core.fixed_columns_repeating<Spark, 1>(Spark(x: 2, vx: 0, tag: 1))[0].x
    total += core.fixed_columns_repeating<Spark, 2>(Spark(x: 2, vx: 0, tag: 1))[1].x
    total += core.fixed_columns_repeating<Spark, 3>(Spark(x: 2, vx: 0, tag: 1))[2].x
    total += core.fixed_columns_repeating<Spark, 4>(Spark(x: 2, vx: 0, tag: 1))[3].x
    total += core.fixed_columns_repeating<Spark, 5>(Spark(x: 2, vx: 0, tag: 1))[4].x
    total += core.fixed_columns_repeating<Spark, 6>(Spark(x: 2, vx: 0, tag: 1))[5].x
    total += core.fixed_columns_repeating<Spark, 7>(Spark(x: 2, vx: 0, tag: 1))[6].x
    total += core.fixed_columns_repeating<Spark, 8>(Spark(x: 2, vx: 0, tag: 1))[7].x
    total += core.fixed_columns_repeating<Spark, 9>(Spark(x: 2, vx: 0, tag: 1))[8].x
    total += core.fixed_columns_repeating<Spark, 10>(Spark(x: 2, vx: 0, tag: 1))[9].x
    total += core.fixed_columns_repeating<Spark, 11>(Spark(x: 2, vx: 0, tag: 1))[10].x
    total += core.fixed_columns_repeating<Spark, 12>(Spark(x: 2, vx: 0, tag: 1))[11].x
    total += core.fixed_columns_repeating<Spark, 13>(Spark(x: 2, vx: 0, tag: 1))[12].x
    total += core.fixed_columns_repeating<Spark, 14>(Spark(x: 2, vx: 0, tag: 1))[13].x
    total += core.fixed_columns_repeating<Spark, 15>(Spark(x: 2, vx: 0, tag: 1))[14].x
    total += core.fixed_columns_repeating<Spark, 16>(Spark(x: 2, vx: 0, tag: 1))[15].x
    total += core.fixed_columns_repeating<Spark, 17>(Spark(x: 2, vx: 0, tag: 1))[16].x
    total += core.fixed_columns_repeating<Spark, 18>(Spark(x: 2, vx: 0, tag: 1))[17].x
    total += core.fixed_columns_repeating<Spark, 19>(Spark(x: 2, vx: 0, tag: 1))[18].x
    total += core.fixed_columns_repeating<Spark, 20>(Spark(x: 2, vx: 0, tag: 1))[19].x
    total += core.fixed_columns_repeating<Spark, 21>(Spark(x: 2, vx: 0, tag: 1))[20].x
    total += core.fixed_columns_repeating<Spark, 22>(Spark(x: 2, vx: 0, tag: 1))[21].x
    total += core.fixed_columns_repeating<Spark, 23>(Spark(x: 2, vx: 0, tag: 1))[22].x
    total += core.fixed_columns_repeating<Spark, 24>(Spark(x: 2, vx: 0, tag: 1))[23].x
    total += core.fixed_columns_repeating<Spark, 25>(Spark(x: 2, vx: 0, tag: 1))[24].x
    total += core.fixed_columns_repeating<Spark, 26>(Spark(x: 2, vx: 0, tag: 1))[25].x
    total += core.fixed_columns_repeating<Spark, 27>(Spark(x: 2, vx: 0, tag: 1))[26].x
    total += core.fixed_columns_repeating<Spark, 28>(Spark(x: 2, vx: 0, tag: 1))[27].x
    total += core.fixed_columns_repeating<Spark, 29>(Spark(x: 2, vx: 0, tag: 1))[28].x
    total += core.fixed_columns_repeating<Spark, 30>(Spark(x: 2, vx: 0, tag: 1))[29].x
    total += core.fixed_columns_repeating<Spark, 31>(Spark(x: 2, vx: 0, tag: 1))[30].x
    total += core.fixed_columns_repeating<Spark, 32>(Spark(x: 2, vx: 0, tag: 1))[31].x
    return total + 3
}
)");
}

TEST_CASE("growable columns preserve over-alignment across construction and growth",
          "[columns][alignment]") {
    for (const auto alignment : {128, 256}) {
        auto source = std::string(R"yugo(
import core
import raw
@align(ALIGNMENT) struct Edirne: ZeroValid { var value: Int = 67 }
struct KotorRow: core.Columnar, ZeroValid {
    var tag: u8
    var wide: Edirne
    var tail: Int
}
func kotor_check(_ rows: borrowing core.Columns<KotorRow>) {
    let view = rows.columns()
    for i in 0..<rows.count() {
        assert(rows[i].wide.value == view.wide[i].value)
        unsafe { assert(raw.address(&view.wide[i]) % UInt(#alignment_of(Edirne)) == 0) }
    }
}
func main() -> Int {
    for capacity in [0, 1, 3] {
        var rows = core.columns<KotorRow>(capacity: capacity)
        assert(rows.is_empty() && rows.columns().wide.count == 0)
        for i in 0..<67 {
            rows.append(KotorRow(tag: u8(i), wide: Edirne(value: i + 67), tail: i))
            kotor_check(rows)
        }
        rows.reserve(200)
        for row in inout rows { row.wide.value += 1 }
        kotor_check(rows)
        for i in 0..<67 {
            assert(rows[i].tag == u8(i) && rows[i].wide.value == i + 68 && rows[i].tail == i)
        }
        rows[0] = KotorRow(tag: 7, wide: Edirne(value: 60), tail: 67)
        let view = rows.mutable_columns()
        view.wide[0].value += 7
        assert(rows[0].wide.value == 67)
        guard let last = rows.pop() else { return 1 }
        assert(last.wide.value == 134)
        rows.truncate(1)
        rows.clear()
        rows.append(KotorRow(tag: 7, wide: Edirne(value: 67), tail: 60))
        kotor_check(rows)
        assert(rows[0].wide.value == 67)
    }
    for count in [0, 1, 3] {
        var zeroed = core.columns_zeroed<KotorRow>(count: count)
        kotor_check(zeroed)
        for row in borrow zeroed {
            assert(row.tag == 0 && row.wide.value == 0 && row.tail == 0)
        }
        zeroed.append(KotorRow(tag: 7, wide: Edirne(value: 67), tail: 60))
        kotor_check(zeroed)
        assert(zeroed[count].wide.value == 67)
    }
    let row = KotorRow(tag: 7, wide: Edirne(value: 67), tail: 60)
    var repeated = core.columns_repeating(row, count: 3)
    assert(core.try_resize_columns(&repeated, count: 67, fill: row))
    kotor_check(repeated)
    assert(repeated[66].wide.value == 67)
    var listed = core.columns_from([row, row, row])
    listed.reserve(9)
    kotor_check(listed)
    let allocator = core.allocator()
    for capacity in [-1, Int.max_value, Int.max_value / #stride_of(Edirne)] {
        if case .some(_) = core.try_columns<KotorRow>(capacity: capacity, allocator: allocator) {
            return 2
        }
        if case .some(_) = core.try_columns_zeroed<KotorRow>(count: capacity, allocator: allocator) {
            return 3
        }
    }
    return listed[2].wide.value
}
)yugo");
        source.replace(source.find("ALIGNMENT"), std::string_view("ALIGNMENT").size(),
                       std::to_string(alignment));
        CAPTURE(alignment);
        concurrency_test::execute(source);
    }
}

TEST_CASE("over-aligned column fields move and destroy exactly once", "[columns][alignment]") {
    concurrency_test::execute(R"yugo(
import core
@align(256) noncopyable struct EdirneLamp {
    let value: Int
    deinit { print(self.value) }
}
struct KotorRow: core.Columnar { var tag: u8; var lamp: EdirneLamp; var tail: Int }
func kotor_row(_ value: Int) -> KotorRow {
    return KotorRow(tag: 7, lamp: EdirneLamp(value: value), tail: value)
}
func main() -> Int {
    var rows = core.columns<KotorRow>(capacity: 0)
    rows.append(kotor_row(1))
    rows.append(kotor_row(2))
    rows.append(kotor_row(3))
    rows.reserve(67)
    rows[0] = kotor_row(4)
    guard let last = rows.pop() else { return 1 }
    assert(last.lamp.value == 3 && last.tail == 3)
    drop(last)
    rows.truncate(1)
    rows.clear()
    rows.append(kotor_row(67))
    return rows[0].lamp.value
}
)yugo",
                              {.output = "1\n3\n2\n4\n67\n"});
}

TEST_CASE("over-aligned columns preserve owned rows after allocation failure",
          "[columns][alignment]") {
    concurrency_test::execute(R"yugo(
import core
@align(256) noncopyable struct EdirneLamp {
    let value: Int
    deinit { print(self.value) }
}
struct KotorRow: core.Columnar { var tag: u8; var lamp: EdirneLamp; var tail: Int }
func kotor_row(_ value: Int) -> KotorRow {
    return KotorRow(tag: 7, lamp: EdirneLamp(value: value), tail: value)
}
func main() -> Int {
    let arena = core.arena(capacity: 3072)
    let allocator = core.arena_allocator(arena)
    guard case .some(var rows) = core.try_columns<KotorRow>(capacity: 1, allocator: allocator)
    else { return 1 }
    rows.append(kotor_row(60))
    assert(!rows.try_reserve(Int.max_value))
    assert(!rows.try_reserve(67))
    assert(rows.count() == 1 && rows.capacity() == 1 && rows[0].lamp.value == 60)
    for i in 1..<67 {
        let capacity = rows.capacity()
        switch rows.try_append(kotor_row(7)) {
        case .ok(_):
            assert(rows.count() == i + 1)
        case .err(let back):
            assert(back.lamp.value == 7 && back.tail == 7)
            assert(rows.count() == i && rows.capacity() == capacity)
            assert(rows[0].lamp.value == 60 && rows[0].tail == 60)
            drop(back)
            rows.clear()
            return 67
        }
    }
    return 2
}
)yugo",
                              {.output = "7\n7\n60\n"});
}
