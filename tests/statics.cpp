#include "collection_support.h"
#include "hosted_compile.h"
#include "object_audit.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>
#include <regex>

using namespace yugo;

namespace {
std::unique_ptr<Compilation> statics(std::string source, bool checking = true,
                                     Profile profile = Profile::Debug, std::string triple = {},
                                     std::vector<std::string> warnings = {}) {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.borrow_check = checking;
    options.profile = profile;
    options.warnings.requested = std::move(warnings);
    if (!triple.empty()) {
        options.target.triple = std::move(triple);
        return compile({{"statics.yugo", std::move(source)}}, options);
    }
    return compile_for_host({{"statics.yugo", std::move(source)}}, options);
}
bool has_code(const Compilation& c, std::string_view code) {
    return std::any_of(c.diagnostics.all().begin(), c.diagnostics.all().end(),
                       [&](const Diagnostic& d) { return d.code == code; });
}
bool contains(std::string_view text, std::string_view part) {
    return text.find(part) != std::string_view::npos;
}
const mir::StaticData& data_of(const Compilation& c, std::string_view name) {
    for (size_t g = 1; g < c.module.globals.size(); ++g) {
        if (c.module.globals[g].name == name) {
            return c.module.statics[g];
        }
    }
    FAIL("no global " << name);
    static const mir::StaticData none;
    return none;
}
mir::GlobalId global_named(const Compilation& c, std::string_view name) {
    for (uint32_t g = 1; g < c.module.globals.size(); ++g) {
        if (c.module.globals[g].name == name) {
            return mir::GlobalId{g};
        }
    }
    return {};
}
#ifdef YUGO_HAS_LLVM
ProcessResult native_run(Compilation& c, unsigned optimization, std::string host = {}) {
    TempDirectory temporary;
    auto object = temporary.path() / "statics.o", binary = temporary.path() / "program";
    auto emitted = emit_llvm(c.module, c.sources, c.diagnostics,
                             {OutputKind::Object, optimization, host.empty()});
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(emitted.success);
    std::string error;
    REQUIRE(write_file(object, emitted.bytes, error));
    std::vector<std::string> command{"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o",
                                     binary.string()};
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
std::string emitted(Compilation& c, OutputKind kind, unsigned optimization) {
    auto output = emit_llvm(c.module, c.sources, c.diagnostics, {kind, optimization, true});
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(output.success);
    return output.bytes;
}
#endif
void check_statics(const std::string& source, std::string_view output = {}) {
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            CAPTURE(checking, profile == Profile::Release);
            auto c = statics(source, checking, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            for (unsigned repeat = 0; repeat < 2; ++repeat) {
                auto result = mir::interpret(c->module);
                INFO(result.error);
                REQUIRE(result.ok());
                CHECK(result.result == 67);
                CHECK(result.output == output);
            }
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                auto result = native_run(*c, optimization);
                INFO(result.err);
                CHECK(result.exit_code == 67);
                CHECK(result.out == output);
            }
#endif
        }
    }
}
const std::string tables = R"(unsafe module
import core
import sync

struct Ops {
    let open: (Int) -> Int
    let count: Int
}
struct Node: ZeroValid {
    var next: *mut Node
    var value: Int
}
enum Shape { case point; case square(Int) }
safe func ohrid_open(_ n: Int) -> Int { return n + 1 }
func squares() -> [Int; 8] {
    var result: [Int; 8] = [0; 8]
    var i = 0
    while i < 8 {
        result[i] = i * i
        i += 1
    }
    return result
}
func pick(_ n: Int) -> Shape {
    if n > 3 { return .square(n) }
    return .point
}
static let kotor_ops: Ops = Ops(open: ohrid_open, count: 6)
static var ohrid_head: Node = Node(next: &ohrid_head, value: 1)
static var bitola_first: Node = Node(next: &bitola_second, value: 2)
static var bitola_second: Node = Node(next: &bitola_first, value: 3)
static let skopje_squares: [Int; 8] = squares()
static let mostar_shape: Shape = pick(7)
static let izmir_name: StaticString = "kotor"
static let sarajevo_nan: u64 = core.bit_pattern(core.f64_from_bits(0x7FF0_0000_0000_0067))
static var bosphorus_table: [u64; 512] = zeroed
static var plovdiv_zero: Node = zeroed
static let tetovo_counter: sync.Atomic<Int> = sync.atomic<Int>(0)
let ankara_limit: Int = 60 + 7
let prizren_ops: Ops = kotor_ops
func main() -> Int {
    bosphorus_table[511] = 2
    _ = tetovo_counter.fetch_add(3, ordering: .relaxed)
    let shape = switch mostar_shape {
    case .point: 0
    case .square(let side): side
    }
    let open = kotor_ops.open
    // 7 + 1 + 2 + 0 + 0 + 2 + 3 + 0 + 0 + 0 + 0 + 6 + 46 = 67
    var total = open(kotor_ops.count) + ohrid_head.next.pointee.value
    total += bitola_first.next.pointee.next.pointee.value + skopje_squares[7] - 49
    total += shape - 7 + Int(bosphorus_table[511]) + tetovo_counter.load(ordering: .relaxed)
    total += Int(sarajevo_nan & 0xFF) - 0x67 + core.string_bytes(izmir_name).count - 5
    total += plovdiv_zero.value
    return total + ankara_limit - 67 + prizren_ops.count + 46
}
)";
}

TEST_CASE("statics and compile-time globals keep their values in every execution", "[statics]") {
    check_statics(tables);
    auto c = statics(tables);
    REQUIRE(c->ok());
    CHECK_FALSE(c->module.initializer);
    for (size_t g = 1; g < c->module.globals.size(); ++g) {
        CAPTURE(c->module.globals[g].name);
        CHECK(c->module.statics[g].present);
    }
}

TEST_CASE("static data is bytes, relocations and undefined ranges", "[statics][mir]") {
    auto c = statics(tables);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    const auto& ops = data_of(*c, "Main.kotor_ops");
    REQUIRE(ops.relocations.size() == 1);
    CHECK(ops.relocations[0].kind == mir::Relocation::Kind::Function);
    CHECK(c->module.functions[ops.relocations[0].target].name == "Main.ohrid_open");
    CHECK(ops.bytes == std::vector<uint8_t>{0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0});
    const auto& head = data_of(*c, "Main.ohrid_head");
    REQUIRE(head.relocations.size() == 1);
    CHECK(head.relocations[0].kind == mir::Relocation::Kind::Global);
    CHECK(head.relocations[0].target == global_named(*c, "Main.ohrid_head").value);
    CHECK(data_of(*c, "Main.bitola_first").relocations[0].target ==
          global_named(*c, "Main.bitola_second").value);
    const auto& name = data_of(*c, "Main.izmir_name");
    REQUIRE(name.relocations.size() == 1);
    CHECK(name.relocations[0].kind == mir::Relocation::Kind::String);
    CHECK(c->module.static_strings.at(name.relocations[0].target) == "kotor");
    const auto& shape = data_of(*c, "Main.mostar_shape");
    CHECK(shape.undefined == std::vector<std::pair<uint64_t, uint64_t>>{{4, 8}});
    CHECK(data_of(*c, "Main.sarajevo_nan").bytes ==
          std::vector<uint8_t>{0x67, 0, 0, 0, 0, 0, 0xF0, 0x7F});
    CHECK(data_of(*c, "Main.bosphorus_table").bytes.empty());
    CHECK(c->module.globals[global_named(*c, "Main.bosphorus_table").value].zeroed);
    CHECK(data_of(*c, "Main.tetovo_counter").bytes.empty());
    auto dump = mir::dump(c->module);
    CHECK(contains(dump, "global $2 static let Main.kotor_ops: Main.Ops = static\n"));
    CHECK(contains(dump, "global $10 static var Main.bosphorus_table: [u64; 512] = zeroed\n"));
    CHECK(contains(dump, "  relocation +0 -> \"kotor\"\n"));
    CHECK(contains(dump, "  undefined +4..+8\n"));
}

TEST_CASE("a global with a link-time value is ready before earlier initializers run", "[statics]") {
    check_statics(R"(
func mark(_ n: Int) -> Int { print(n); return n }
let first: Int = mark(later)
let later: Int = 67
func main() -> Int { return first }
)",
                  "67\n");
}

TEST_CASE("the interpreter still finds reads of padding in static data", "[statics]") {
    const std::string source = R"(unsafe module
import raw
struct Padded {
    let tag: u8
    let value: Int
}
static let ohrid_padded: Padded = Padded(tag: 1, value: 66)
func main() -> Int {
    let address: *Padded = &ohrid_padded
    let bytes: *u8 = raw.cast_const<Padded, u8>(address)
    return Int(bytes[INDEX]) + ohrid_padded.value
}
)";
    auto read = [&](std::string_view index) {
        auto text = std::regex_replace(source, std::regex("INDEX"), std::string(index));
        auto c = statics(text);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        CHECK(data_of(*c, "Main.ohrid_padded").undefined ==
              std::vector<std::pair<uint64_t, uint64_t>>{{9, 16}});
        return mir::interpret(c->module);
    };
    auto tag = read("8");
    INFO(tag.error);
    CHECK(tag.ok());
    CHECK(tag.result == 67);
    auto padding = read("9");
    CHECK_FALSE(padding.ok());
    CHECK(contains(padding.error, "uninitialized"));
}

namespace {
std::vector<std::string> runtime_reasons(const Compilation& c) {
    std::vector<std::string> reasons;
    for (const auto& d : c.diagnostics.all()) {
        if (d.code == "W0010" && !d.labels.empty()) {
            reasons.push_back(d.labels.front().message);
        }
    }
    return reasons;
}
}

TEST_CASE("initializers that need the run time stay there, and W0010 says why", "[statics]") {
    struct Case {
        std::string source;
        std::string_view reason;
    };
    const std::string mark = "func mark(_ n: Int) -> Int { print(n); return n }\n";
    const Case cases[] = {
        {mark + "let ohrid: Int = mark(67)", "its initializer prints, which uses standard output"},
        {"var ohrid: Int = 60\nlet bitola: Int = unsafe_read()\n"
         "func unsafe_read() -> Int { unsafe { return ohrid } }",
         "its initializer reads 'Main.ohrid', a var whose value can change at run time"},
        {"let ohrid: Int = later\nlet later: Int = 67",
         "its initializer uses 'Main.later' before its initializer runs"},
        {mark + "let ohrid: Int = mark(1)\nlet bitola: Int = ohrid",
         "its initializer uses 'Main.ohrid', which is initialized at run time"},
        {"let ohrid: Int = grow(9223372036854775807)\nfunc grow(_ n: Int) -> Int { return n + 1 }",
         "its initializer traps: integer overflow"},
        {"import core\nlet ohrid: Shared<Int> = core.shared<Int>(67)",
         "its initializer uses contextual effects"},
        {"let ohrid: Int = spin(0)\nfunc spin(_ n: Int) -> Int { var i = n\n while i < 3000000 { "
         "i += 1 }\n return i }",
         "its initializer takes more than 1000000 steps"},
        {"@extern(\"C\") unsafe func c_value() -> Int\nlet ohrid: Int = read()\n"
         "func read() -> Int { unsafe { return c_value() } }",
         "its initializer calls the foreign function 'c_value'"},
        {"func big() -> [[Int; 3000]; 3000] { return [[67; 3000]; 3000] }\n"
         "let ohrid: Int = big()[1][1]",
         "its initializer exceeds a compile-time evaluation limit: interpreter element budget "
         "exceeded"},
    };
    for (const auto& kotor : cases) {
        CAPTURE(kotor.source);
        auto c = statics(kotor.source + "\nfunc main() {}", true, Profile::Debug, {}, {"W0010"});
        INFO(c->diagnostics.render_text(c->sources));
        CHECK_FALSE(has_code(*c, "E0901"));
        auto reasons = runtime_reasons(*c);
        CHECK(std::any_of(reasons.begin(), reasons.end(),
                          [&](const std::string& r) { return r.starts_with(kotor.reason); }));
        CHECK_FALSE(c->diagnostics.has_errors());
        CHECK(c->module.initializer);
    }
    auto shared =
        statics("import core\nlet ohrid: Shared<Int> = core.shared<Int>(67)\nfunc main() {}", true,
                Profile::Debug, {}, {"W0010"});
    REQUIRE_FALSE(shared->diagnostics.all().empty());
    const auto& d = shared->diagnostics.all().front();
    CHECK(shared->sources.text(d.labels.front().span) == "core.shared<Int>(67)");
    CHECK(std::any_of(d.notes.begin(), d.notes.end(), [](const std::string& note) {
        return note.starts_with("inside the standard library: core.shared<i64> -> core.allocator");
    }));
    auto quiet = statics(mark + "let ohrid: Int = mark(67)\nfunc main() {}");
    CHECK(quiet->diagnostics.all().empty());
}

namespace {
std::unique_ptr<Compilation> statics_with(std::string root, std::string module,
                                          std::string library) {
    CompileOptions options;
    options.load_module = [module, library](std::string_view name) -> ModuleLoadResult {
        if (name == module) {
            return {{{module + ".yugo", library}}, {}};
        }
        return collection_test::library(name);
    };
    options.warnings.requested = {"W0010"};
    return compile_for_host({{"statics.yugo", std::move(root)}}, options);
}
std::vector<std::string> runtime_globals(const Compilation& c) {
    std::vector<std::string> names;
    for (size_t g = 1; g < c.module.globals.size(); ++g) {
        if (!c.module.globals[g].external && !c.module.statics[g].present) {
            names.push_back(c.module.globals[g].name);
        }
    }
    return names;
}
}

TEST_CASE("one module's evaluation does not spend another's budget", "[statics]") {
    std::string bursa = "func spin(_ n: Int) -> Int {\n    var i = 0\n    while i < n { i += 1 }\n"
                        "    return i\n}\n";
    for (int k = 0; k < 24; ++k) {
        bursa += "public let tur" + std::to_string(k) + ": Int = spin(90000)\n";
    }
    auto c = statics_with("import bursa\nlet ohrid: Int = 60 + 7\nfunc main() -> Int { return "
                          "ohrid + bursa.tur0 - 90000 }",
                          "bursa", bursa);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto runtime = runtime_globals(*c);
    CHECK(std::find(runtime.begin(), runtime.end(), "Main.ohrid") == runtime.end());
    CHECK(std::find(runtime.begin(), runtime.end(), "bursa.tur0") == runtime.end());
    CHECK(std::find(runtime.begin(), runtime.end(), "bursa.tur23") != runtime.end());
    CHECK(c->diagnostics.render_text(c->sources)
              .find("comes after its module's compile-time evaluation budget is spent") !=
          std::string::npos);
}

TEST_CASE("earlier modules' large globals leave later modules their memory", "[statics]") {
    auto c = statics_with("import edirne\nlet ikinci: [Int; 262144] = [6; 262144]\n"
                          "func main() -> Int { return edirne.tablo[1] + ikinci[2] + 54 }",
                          "edirne", "public let tablo: [Int; 393216] = [7; 393216]\n");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(runtime_globals(*c).empty());
    CHECK(data_of(*c, "edirne.tablo").bytes.size() == 393216 * 8);
    CHECK(data_of(*c, "Main.ikinci").bytes.size() == 262144 * 8);
}

TEST_CASE("E0843 reports statics that cannot be initialized at compile time",
          "[statics][diagnostics]") {
    auto c = statics(R"(
func mark(_ n: Int) -> Int { print(n); return n }
func twice(_ n: Int) -> Int { return mark(n) * 2 }
static let ohrid: Int = twice(67)
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->diagnostics.all().size() == 1);
    const auto& d = c->diagnostics.all().front();
    CHECK(d.code == "E0843");
    CHECK(d.message == "static 'Main.ohrid' cannot be initialized at compile time");
    CHECK(c->sources.text(d.span) == "let ohrid: Int = twice(67)");
    REQUIRE(d.labels.size() >= 3);
    CHECK(c->sources.text(d.labels[0].span) == "print(n)");
    CHECK(d.labels[0].message == "its initializer prints, which uses standard output (print, io "
                                 "and core.Console)");
    CHECK(c->sources.text(d.labels[1].span) == "mark(n)");
    CHECK(d.labels[1].message == "in 'Main.mark', called here");
    CHECK(c->sources.text(d.labels[2].span) == "twice(67)");
    CHECK(d.labels[2].message == "in 'Main.twice', called here");
    REQUIRE_FALSE(d.notes.empty());
    CHECK(contains(d.notes.front(), "without effects outside the program"));
    CHECK(contains(c->diagnostics.render_json(c->sources), "\"code\":\"E0843\""));

    const std::pair<std::string, std::string> more[] = {
        {"static let ohrid: Int = 9223372036854775807 + bump()\nfunc bump() -> Int { return 1 }",
         "integer overflow"},
        {"static var ohrid: Int = 67\nstatic let bitola: Int = read()\n"
         "func read() -> Int { unsafe { return ohrid } }",
         "reads 'Main.ohrid', a var"},
        {"static let ohrid: Int = read()\nstatic let bitola: Int = 67\n"
         "func read() -> Int { return bitola }",
         "reads 'Main.bitola' before its initializer completes"},
        {"static let ohrid: [Int; 600000] = make()\nfunc make() -> [Int; 600000] { return "
         "[0; 600000] }",
         "budget"},
    };
    for (const auto& [source, reason] : more) {
        CAPTURE(source);
        auto m = statics(source);
        INFO(m->diagnostics.render_text(m->sources));
        CHECK(has_code(*m, "E0843"));
        CHECK_FALSE(has_code(*m, "E0901"));
        bool found = false;
        for (const auto& d : m->diagnostics.all()) {
            for (const auto& label : d.labels) {
                found |= contains(label.message, reason);
            }
        }
        CHECK(found);
    }
    for (const auto& source :
         {std::string("static let ohrid: (Int) -> Int = zeroed"),
          std::string("static let ohrid: StaticString = zeroed"),
          std::string("struct R { let id: Int\n deinit {} }\nstatic var ohrid: R = zeroed"),
          std::string("struct R { let id: Int }\nstatic var ohrid: R = zeroed"),
          std::string("enum E { case first(StaticString); case second }\nstatic let ohrid: E = "
                      "zeroed")}) {
        CAPTURE(source);
        auto z = statics(source);
        CHECK(has_code(*z, "E0843"));
        CHECK_FALSE(has_code(*z, "E0901"));
    }
    auto named = statics("let zeroed: Int = 67\nlet ohrid: Int = zeroed\n"
                         "static let bitola: Int = (zeroed)\nfunc main() -> Int { return bitola }");
    INFO(named->diagnostics.render_text(named->sources));
    REQUIRE(named->ok());
    CHECK(mir::interpret(named->module).result == 67);
}

TEST_CASE("builds without the runtime require every global to fold", "[statics][environment]") {
    auto c = statics(R"(
@extern("C") unsafe func kotor_read() -> Int
let ohrid: Int = read()
func read() -> Int { unsafe { return kotor_read() } }
@export("C", name: "kotor_value")
func kotor_value() -> Int { return ohrid }
)",
                     true, Profile::Debug, "arm64-none");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(has_code(*c, "E0843"));
    CHECK_FALSE(has_code(*c, "E0840"));
    CHECK_FALSE(has_code(*c, "E0901"));
    const auto& d = c->diagnostics.all().front();
    CHECK(d.message == "global 'Main.ohrid' cannot be initialized at compile time, which a "
                       "bare-metal build needs: it has no start-up code");
    CHECK(d.labels.front().message == "its initializer calls the foreign function 'kotor_read'");
    auto table = statics(R"(
@repr("C")
struct Ops { let read: () -> Int }
func kotor_print() -> Int { print(67); return 67 }
@export("C", name: "kotor_ops")
static let kotor_ops: Ops = Ops(read: kotor_print)
)",
                         true, Profile::Debug, "arm64-none");
    INFO(table->diagnostics.render_text(table->sources));
    CHECK(has_code(*table, "E0840"));
    CHECK_FALSE(has_code(*table, "E0843"));
}

TEST_CASE("E0844 rejects invalid linkage and placement attributes", "[statics][diagnostics]") {
    const std::pair<std::string, std::string> cases[] = {
        {"@section(\".data.kotor\") let ohrid: Int = 67", "needs a static"},
        {"@align(64) var ohrid: Int = 67", "needs a static"},
        {"@export(\"C\", name: \"ohrid\") let ohrid: Int = 67", "needs a static"},
        {"@weak static let ohrid: Int = 67", "@weak applies to exported symbols"},
        {"@align(48) static let ohrid: Int = 67", "power of two"},
        {"@align(131072) static let ohrid: Int = 67", "power of two"},
        {"@section(\"kotor data\") static let ohrid: Int = 67", "section name"},
        {"@section(\"\") static let ohrid: Int = 67", "section name"},
        {"@section(\".a\") @section(\".b\") static let ohrid: Int = 67", "more than once"},
        {"@used(1) static let ohrid: Int = 67", "takes no arguments"},
        {"@extern(\"C\") @section(\".a\") let ohrid: Int", "@extern global"},
        {"@extern(\"C\") static let ohrid: Int", "cannot be @extern"},
        {"@inline(.always) static let ohrid: Int = 67", "applies to functions"},
        {"@cold struct Ohrid {}", "applies to functions"},
        {"@section(\".a\") struct Ohrid {}", "functions and static variables"},
        {"@inline(.sometimes) func ohrid() {}", "@inline, @inline(.always) or @inline(.never)"},
        {"@inline(1) func ohrid() {}", "@inline, @inline(.always) or @inline(.never)"},
        {"@inline @inline(.never) func ohrid() {}", "more than once"},
        {"@inline static let ohrid: Int = 67", "applies to functions"},
        {"@naked @inline unsafe func ohrid() -> Never { asm(\"b .\", options: "
         "[.no_return]) }",
         "never inlined"},
        {"@inline @extern(\"C\") unsafe func ohrid()", "an @extern function is defined elsewhere"},
        {"@weak func ohrid() {}", "@weak applies to exported symbols"},
        {"@naked @inline(.always) unsafe func ohrid() -> Never { asm(\"b .\", options: "
         "[.no_return]) }",
         "never inlined"},
        {"@cold @extern(\"C\") unsafe func ohrid()", "an @extern function is defined elsewhere"},
    };
    for (const auto& [source, message] : cases) {
        CAPTURE(source);
        auto c = statics(source + "\nfunc main() {}", true, Profile::Debug, "arm64-linux");
        INFO(c->diagnostics.render_text(c->sources));
        CHECK_FALSE(has_code(*c, "E0901"));
        bool found = false;
        for (const auto& d : c->diagnostics.all()) {
            found |= d.code == "E0844" && contains(d.message, message);
        }
        CHECK(found);
    }
    auto macho = statics("@section(\".data.kotor\") static let ohrid: Int = 67\nfunc main() {}",
                         true, Profile::Debug, "arm64-macos");
    CHECK(has_code(*macho, "E0844"));
    for (const auto& source : {
             std::string("@export(\"C\", name: \"ohrid\") static let ohrid: StaticString = \"a\""),
             std::string("@export(\"C\", name: \"main\") static let ohrid: Int = 67"),
             std::string(
                 "@export(\"C\", name: \"ohrid\") static let ohrid: Int = 67\n@export(\"C\", "
                 "name: \"ohrid\") func bitola() {}"),
         }) {
        CAPTURE(source);
        auto c = statics(source + "\nfunc main() {}", true, Profile::Debug, "arm64-linux");
        CHECK(has_code(*c, "E0805"));
        CHECK_FALSE(has_code(*c, "E0901"));
    }
}

TEST_CASE("MIR rejects malformed static data and placement", "[statics][mir]") {
    auto c = statics(R"(unsafe module
import core
struct Ops { let open: (Int) -> Int; let count: Int }
safe func ohrid_open(_ n: Int) -> Int { return n + 1 }
func mark(_ n: Int) -> Int { print(n); return n }
static let kotor_ops: Ops = Ops(open: ohrid_open, count: 6)
static var ohrid_head: *mut Ops = nil
static let izmir_name: StaticString = "kotor"
let bitola: Int = mark(61)
func main() -> Int {
    let open = kotor_ops.open
    return open(bitola) - 6 + core.string_bytes(izmir_name).count + 6
}
)",
                     true, Profile::Debug, "arm64-linux");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto ops = global_named(*c, "Main.kotor_ops").value;
    auto name = global_named(*c, "Main.izmir_name").value;
    auto bitola = global_named(*c, "Main.bitola").value;
    auto publication = [&](mir::Module& m) -> mir::Instruction& {
        for (auto initializer : m.initializers) {
            for (auto& block : m.functions[initializer.value].blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == mir::Op::GlobalInit) {
                        return in;
                    }
                }
            }
        }
        throw std::logic_error("test needs a publication");
    };
    const std::vector<std::function<void(mir::Module&)>> mutations{
        [&](auto& m) { m.statics.pop_back(); },
        [&](auto& m) { m.statics[ops].bytes.resize(7); },
        [&](auto& m) { m.statics[ops].relocations[0].offset = 12; },
        [&](auto& m) { m.statics[ops].relocations.push_back(m.statics[ops].relocations[0]); },
        [&](auto& m) { m.statics[ops].relocations[0].target = UINT32_MAX; },
        [&](auto& m) { m.statics[ops].relocations[0].addend = 4; },
        [&](auto& m) { m.statics[ops].relocations[0].target = m.initializer.value; },
        [&](auto& m) {
            m.statics[ops].relocations[0].kind = mir::Relocation::Kind::Global;
            m.statics[ops].relocations[0].addend = 1000;
        },
        [&](auto& m) { m.statics[name].relocations[0].target = 67; },
        [&](auto& m) { m.statics[name].relocations[0].addend = 7; },
        [&](auto& m) { m.statics[ops].undefined = {{4, 12}}; },
        [&](auto& m) { m.statics[ops].undefined = {{12, 9}}; },
        [&](auto& m) { m.statics[ops].present = false; },
        [&](auto& m) { m.statics[bitola].present = true; },
        [&](auto& m) { publication(m).place.base = mir::GlobalId{ops}; },
        [&](auto& m) { m.initializer = {}; },
        [&](auto& m) { m.globals[ops].placement.weak = true; },
        [&](auto& m) { m.globals[ops].placement.alignment = 48; },
        [&](auto& m) { m.globals[ops].placement.section = "kotor data"; },
        [&](auto& m) { m.globals[ops].placement.retained = true; },
        [&](auto& m) { m.globals[bitola].placement.used = true; },
        [&](auto& m) { m.globals[ops].exported = true; },
        [&](auto& m) { m.globals[bitola].zeroed = true; },
        [&](auto& m) { m.functions[m.main.value].placement.weak = true; },
        [&](auto& m) {
            m.functions[m.main.value].naked = true;
            m.functions[m.main.value].inline_policy = cfg::InlinePolicy::Always;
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
        CHECK_FALSE(mir::interpret(module).ok());
    }
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("static data lands in read-only, writable and zero sections", "[statics][native]") {
    const std::string source = R"(unsafe module
import sync
@repr("C")
struct Ops {
    let read: (Int) -> Int
    let owner: *u8
    let count: Int
}
@extern("C", name: "__this_module") let this_module: u8
safe func kotor_read(_ n: Int) -> Int { return n + 1 }
@export("C", name: "kotor_table")
static let kotor_table: Ops = Ops(read: kotor_read, owner: &this_module, count: 67)
@export("C", name: "kotor_head")
static var kotor_head: *mut Int = nil
static var ohrid_list: [*mut Int; 2] = [&ohrid_value, &ohrid_value]
static var ohrid_value: Int = 67
@section(".data..page_aligned") @align(4096) @export("C", name: "bosphorus_tables")
static var bosphorus_tables: [u64; 512] = zeroed
@used @section(".modinfo")
static let kotor_info: [u8; 9] = [107, 111, 116, 111, 114, 61, 54, 55, 0]
@retain @section("kotor_retained")
static let kotor_kept: u32 = 67
@weak @export("C", name: "kotor_weak")
static let kotor_weak: Int = 67
static let kotor_counter: sync.Atomic<u64> = sync.atomic<u64>(0)
@section(".text.boot") @align(2048) @export("C", name: "kotor_boot")
func kotor_boot() -> Int { return ohrid_list[1].pointee }
@cold @inline(.never) func kotor_slow(_ n: Int) -> Int { return n * 3 }
@inline(.always) func kotor_fast(_ n: Int) -> Int { return n + 2 }
@weak @export("C", name: "kotor_entry")
func kotor_entry(_ n: Int) -> Int {
    _ = kotor_counter.fetch_add(1, ordering: .relaxed)
    return kotor_fast(n) + kotor_slow(n) + Int(bosphorus_tables[n])
}
)";
    auto c = statics(source, true, Profile::Debug, "arm64-none");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        CAPTURE(optimization);
        auto object = emitted(*c, OutputKind::Object, optimization);
        auto sections = object_audit::sections(object);
        auto section = [&](std::string_view name) -> const object_audit::Section* {
            for (const auto& s : sections) {
                if (s.name == name) {
                    return &s;
                }
            }
            return nullptr;
        };
        auto symbol = [&](std::string_view name) -> std::optional<object_audit::Symbol> {
            for (const auto& s : object_audit::symbols(object)) {
                if (s.name == name) {
                    return s;
                }
            }
            return std::nullopt;
        };
        auto table = symbol("kotor_table");
        REQUIRE(table);
        CHECK(table->binding == 1);
        CHECK(table->type == 1);
        CHECK(table->size == 24);
        CHECK(table->section == ".rodata.kotor_table");
        CHECK(symbol("kotor_head")->section == ".bss.kotor_head");
        CHECK(symbol("kotor_weak")->binding == 2);
        CHECK(symbol("kotor_entry")->binding == 2);
        REQUIRE(section(".data..page_aligned"));
        CHECK(section(".data..page_aligned")->alignment == 4096);
        REQUIRE(section(".modinfo"));
        CHECK(section(".modinfo")->size == 9);
        REQUIRE(section("kotor_retained"));
        CHECK((section("kotor_retained")->flags & 0x200000) != 0); // SHF_GNU_RETAIN
        REQUIRE(section(".text.boot"));
        CHECK(section(".text.boot")->alignment >= 2048);
        CHECK(symbol("kotor_boot")->section == ".text.boot");
        bool absolute = false;
        for (const auto& relocation : object_audit::relocations(object)) {
            CAPTURE(relocation.section, relocation.type);
            CHECK_FALSE(object_audit::aarch64_got_or_tls(relocation.type));
            absolute |= relocation.section == ".rela.rodata.kotor_table" && relocation.type == 257;
        }
        CHECK(absolute);
        auto undefined = object_audit::undefined_symbols(object);
        CHECK(std::find(undefined.begin(), undefined.end(), "__this_module") != undefined.end());
        auto ir = emitted(*c, OutputKind::LLVM, optimization);
        CHECK_FALSE(std::regex_search(ir, std::regex("@yugo_[A-Za-z0-9_]*_ready_[0-9a-f]{20} = ")));
        CHECK(contains(ir, "@llvm.used = appending global"));
        CHECK(contains(ir, "@llvm.compiler.used = appending global"));
        CHECK(std::regex_search(
            ir, std::regex(R"(@kotor_table = dso_local (local_unnamed_addr )?constant)")));
        CHECK(std::regex_search(
            ir, std::regex(R"(@kotor_weak = weak dso_local (local_unnamed_addr )?constant)")));
        CHECK(std::regex_search(ir, std::regex(R"(define weak dso_local [^\n]*@kotor_entry\()")));
        CHECK(std::regex_search(
            ir,
            std::regex(
                R"(define dso_local [^\n]*@kotor_boot\([^\n]*section ".text.boot" align 2048)")));
        if (optimization == 0) {
            std::smatch slow;
            REQUIRE(
                std::regex_search(ir, slow, std::regex(R"(define [^\n]*kotor_slow[^\n]*#(\d+))")));
            CHECK(std::regex_search(ir, std::regex("attributes #" + slow[1].str() +
                                                   R"( = \{[^\n]*cold[^\n]*noinline)")));
            CHECK_FALSE(
                std::regex_search(ir, std::regex(R"(@yugo_Main_kotor_fast_[0-9a-f]{20}\()")));
        }
    }
}

TEST_CASE("a C host reads exported statics and overrides weak definitions",
          "[statics][native][ffi]") {
    auto c = statics(R"(unsafe module
@repr("C")
struct Pair {
    let first: i64
    let second: i64
}
@export("C", name: "ohrid_pair")
static let ohrid_pair: Pair = Pair(first: 60, second: 6)
@weak @export("C", name: "ohrid_extra")
static let ohrid_extra: i64 = 0
@weak @export("C", name: "ohrid_bonus")
func ohrid_bonus() -> i64 { return 0 }
@export("C", name: "ohrid_total")
func ohrid_total() -> i64 { return ohrid_pair.first + ohrid_pair.second + ohrid_extra + ohrid_bonus() }
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        auto run = native_run(*c, optimization, R"(
#include <stdint.h>
struct pair { int64_t first, second; };
extern const struct pair ohrid_pair;
int64_t ohrid_extra = 1;
int64_t ohrid_bonus(void) { return 0; }
int64_t ohrid_total(void);
int main(void) { return ohrid_pair.first == 60 ? (int)ohrid_total() : 1; }
)");
        INFO(run.err);
        CHECK(run.exit_code == 67);
    }
}
#endif
