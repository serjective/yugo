#include "collection_support.h"
#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>
#include <regex>
#include <sstream>

using namespace yugo;

namespace {
std::unique_ptr<Compilation> raw_program(std::string source, std::string triple = {},
                                         bool checking = true, Profile profile = Profile::Debug) {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.borrow_check = checking;
    options.profile = profile;
    if (!triple.empty()) {
        options.target.triple = std::move(triple);
        return compile({{"raw_address.yugo", std::move(source)}}, options);
    }
    return compile_for_host({{"raw_address.yugo", std::move(source)}}, options);
}
bool contains(std::string_view text, std::string_view part) {
    return text.find(part) != std::string_view::npos;
}
std::vector<const Diagnostic*> errors(const Compilation& c, std::string_view code) {
    std::vector<const Diagnostic*> found;
    for (const auto& d : c.diagnostics.all()) {
        if (d.code == code) {
            found.push_back(&d);
        }
    }
    return found;
}
#ifdef YUGO_HAS_LLVM
std::string emitted(Compilation& c, OutputKind kind, unsigned optimization) {
    auto output = emit_llvm(c.module, c.sources, c.diagnostics, {kind, optimization, true});
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(output.success);
    return output.bytes;
}
ProcessResult native_run(Compilation& c, unsigned optimization) {
    TempDirectory temporary;
    auto object = temporary.path() / "raw_address.o", binary = temporary.path() / "program";
    auto bytes = emitted(c, OutputKind::Object, optimization);
    std::string error;
    REQUIRE(write_file(object, bytes, error));
    auto link = run_process(
        {"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()}, 120);
    INFO(link.err);
    REQUIRE(link.ok());
    return run_process({binary.string()}, 60);
}
#endif
const std::string round_trips = R"(unsafe module
import raw
import sync
import arm64
import target

struct Link {
    var next: *mut Link
}
struct Ohrid {
    var value: Int
    var link: Link
}
static var bitola_value: Int = 9
func kotor_volatile() -> Int {
    var byte: u8 = 0
    var half: i16 = 0
    var word: u32 = 0
    var long: u64 = 0
    var flag = false
    var target = 3
    var pointer: *mut Int = nil
    raw.volatile_store<u8>(&byte, 1)
    raw.volatile_store<i16>(&half, -2)
    raw.volatile_store<u32>(&word, 3)
    raw.volatile_store<u64>(&long, 4)
    raw.volatile_store<Bool>(&flag, true)
    raw.volatile_store<*mut Int>(&pointer, &target)
    var total = Int(raw.volatile_load<u8>(raw.as_const(&byte)))
    total += Int(raw.volatile_load<i16>(raw.as_const(&half)))
    total += Int(raw.volatile_load<u32>(raw.as_const(&word)))
    total += Int(raw.volatile_load<u64>(raw.as_const(&long)))
    if raw.volatile_load<Bool>(raw.as_const(&flag)) { total += 1 }
    total += raw.volatile_load<*mut Int>(raw.as_const(&pointer)).pointee
    return total // 1 - 2 + 3 + 4 + 1 + 3 = 10
}
func main() -> Int {
    var table: [u64; 4] = [1, 2, 3, 4]
    let first: *mut u64 = &table[0]
    let address = raw.address(raw.as_const(first))
    let back: *mut u64 = raw.from_address<u64>(address + 16)
    var total = Int(back.pointee)                                         // 3
    total += Int(raw.with_address(first, address + 8).pointee)            // 2
    total += Int(raw.byte_offset(first, by: 24).pointee)                  // 4
    total += raw.distance(raw.as_const(back), from: raw.as_const(first))  // 2
    if raw.is_aligned(raw.as_const(first), 8) { total += 1 }              // 1
    if raw.address(raw.as_const(first)) % 8 == 0 { total += 1 }           // 1
    // A static's address and back.
    let statics: *mut Int = raw.from_address<Int>(raw.address(raw.as_const(&bitola_value)))
    total += statics.pointee                                              // 9
    // Heap storage through the system allocator.
    let allocator = raw.system_allocator()
    let allocate = allocator.allocate
    let deallocate = allocator.deallocate
    let heap = raw.from_void<u32>(allocate(allocator.context, 16, 16))
    heap.pointee = 5
    total += Int(raw.from_address<u32>(raw.address(raw.as_const(heap))).pointee)  // 5
    if raw.is_aligned(raw.as_const(heap), 16) { total += 1 }              // 1
    deallocate(allocator.context, raw.erase(heap), 16, 16)
    var node = Ohrid(value: 26, link: Link(next: nil))
    let link: *mut Link = &node.link
    total += raw.container_of<Ohrid, _>(link, "link").pointee.value       // 26
    total += raw.container_of_const<Ohrid, _>(raw.as_const(link), "link").pointee.value - 26
    const if target.is_arm64 {
        arm64.dmb(.sy)
        arm64.dmb(.ishld)
        arm64.dsb(.oshst)
        arm64.dsb(.nsh)
    }
    sync.fence(.sequentially_consistent)
    sync.compiler_fence(.sequentially_consistent)
    sync.compiler_fence(.relaxed)
    return total + kotor_volatile() + 3 // 54 + 10 + 3 = 67
}
)";
}

TEST_CASE("addresses, container_of and volatile accesses agree in every execution",
          "[raw-address]") {
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            CAPTURE(checking, profile == Profile::Release);
            auto c = raw_program(round_trips, {}, checking, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            for (unsigned repeat = 0; repeat < 2; ++repeat) {
                auto result = mir::interpret(c->module);
                INFO(result.error);
                REQUIRE(result.ok());
                CHECK(result.result == 67);
            }
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                auto result = native_run(*c, optimization);
                INFO(result.err);
                CHECK(result.exit_code == 67);
            }
#endif
        }
    }
}

TEST_CASE("prefetch consumes only the pointer value", "[raw-address][prefetch]") {
    const std::string sarajevo = R"(import raw
@no_trap
@no_alloc
@export("C", name: "mostar_hint")
func mostar_hint(_ izmir: *u8, _ ankara: *mut u8) {
    raw.prefetch(izmir)
    raw.prefetch_write(ankara)
}
func main() -> Int {
    raw.prefetch<Void>(nil)
    raw.prefetch_write<Void>(nil)
    var nis: [u8; 2] = [67, 0]
    unsafe {
        let kotor: *mut u8 = &nis[0]
        let budva = raw.offset(kotor, by: 2)
        mostar_hint(raw.as_const(budva), budva)
        let bosna = raw.as_const(kotor)
        let sava = inout nis[0]
        mostar_hint(bosna, kotor)
        sava.pointee = 67
        let skadar = raw.system_allocator()
        switch raw.allocate<u8>(count: 1, allocator: skadar) {
        case .none: return 1
        case .some(let edirne):
            let sofia = raw.as_const(edirne)
            raw.deallocate(edirne, count: 1, allocator: skadar)
            mostar_hint(sofia, edirne)
        }
    }
    return Int(nis[0])
}
)";
    for (auto profile : {Profile::Debug, Profile::Release}) {
        auto belgrade = raw_program(sarajevo, {}, true, profile);
        INFO(belgrade->diagnostics.render_text(belgrade->sources));
        REQUIRE(belgrade->ok());
        auto edirne = mir::interpret(belgrade->module);
        INFO(edirne.error);
        REQUIRE(edirne.ok());
        CHECK(edirne.result == 67);
#ifdef YUGO_HAS_LLVM
        auto opt = profile == Profile::Debug ? 0u : 2u;
        auto izmir = emitted(*belgrade, OutputKind::LLVM, opt);
        CHECK(contains(izmir, "call void @llvm.prefetch."));
        CHECK(contains(izmir, "i32 0, i32 3, i32 1)"));
        CHECK(contains(izmir, "i32 1, i32 3, i32 1)"));
        if (opt == 2) {
            auto sarajevo_assembly = emitted(*belgrade, OutputKind::Assembly, opt);
            if (belgrade->module.target.architecture == Architecture::Arm64) {
                CHECK(contains(sarajevo_assembly, "pldl1keep"));
                CHECK(contains(sarajevo_assembly, "pstl1keep"));
            } else {
                CHECK(contains(sarajevo_assembly, "prefetch"));
            }
        }
        auto ankara = native_run(*belgrade, opt);
        INFO(ankara.err);
        CHECK(ankara.exit_code == 67);
#endif
    }
}

TEST_CASE("the interpreter keeps addresses within their provenance", "[raw-address]") {
    const std::pair<std::string, std::string> cases[] = {
        {"let uart: *mut u8 = raw.from_address<u8>(0x0900_0000)\nraw.volatile_store<u8>(uart, 1)",
         "no exposed storage at this address"},
        {"var a = 1\nvar b = 2\nlet p: *mut Int = &b\n"
         "let q: *mut Int = raw.from_address<Int>(raw.address(raw.as_const(&a)) + (1 << 32))\n"
         "_ = p\n_ = q.pointee",
         "no exposed storage at this address"},
        {"var a: [Int; 2] = [1, 2]\nlet p: *mut Int = &a[0]\n"
         "_ = raw.with_address(p, raw.address(raw.as_const(p)) + 64).pointee",
         "raw.with_address leaves its allocation"},
        {"var a: [Int; 2] = [1, 2]\nlet p: *mut Int = &a[0]\n_ = raw.byte_offset(p, by: -8)",
         "raw.byte_offset leaves its allocation"},
        {"var a = 1\nvar b = 2\n_ = raw.distance(raw.as_const(&a), from: raw.as_const(&b))",
         "raw.distance between pointers into different allocations"},
        {"var link = Link(next: nil)\nlet p: *mut Link = &link\n"
         "_ = raw.container_of<Ohrid, _>(p, \"link\")",
         "raw.container_of leaves its allocation"},
        {"var a: [u32; 2] = [1, 2]\nlet p: *mut u32 = &a[0]\n"
         "_ = raw.volatile_load<u32>(raw.as_const(raw.byte_offset(p, by: 1)))",
         "misaligned raw access"},
        {"var a = 1\n_ = raw.is_aligned(raw.as_const(&a), 3)",
         "raw.is_aligned needs a power-of-two alignment"},
    };
    for (const auto& [body, message] : cases) {
        CAPTURE(body);
        std::string indented;
        std::istringstream lines(body);
        for (std::string line; std::getline(lines, line);) {
            indented += "    " + line + "\n";
        }
        auto c = raw_program("unsafe module\nimport raw\nstruct Link { var next: *mut Link }\n"
                             "struct Ohrid { var value: Int; var link: Link }\n"
                             "func main() -> Int {\n" +
                             indented + "    return 0\n}\n");
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        CHECK_FALSE(result.ok());
        CHECK(contains(result.error, message));
    }
#ifdef YUGO_HAS_LLVM
    auto c = raw_program("unsafe module\nimport raw\nfunc main() -> Int {\n    var a = 1\n"
                         "    let alignment: UInt = UInt(a) + 2\n"
                         "    if raw.is_aligned(raw.as_const(&a), alignment) { return 1 }\n"
                         "    return 0\n}\n");
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        auto run = native_run(*c, optimization);
        CHECK(run.exit_code == 101);
        CHECK(contains(run.err, "raw.is_aligned needs a power-of-two alignment"));
    }
#endif
}

TEST_CASE("raw address and hardware primitives report precise diagnostics",
          "[raw-address][diagnostics]") {
    auto mismatch = raw_program(R"(unsafe module
import raw
struct Pair {
    var a: Int
    var b: u8
}
func main() -> Int {
    var p = Pair(a: 1, b: 2)
    let q: *mut Int = &p.a
    _ = raw.container_of<Pair, _>(q, "b")
    return 0
}
)");
    auto reports = errors(*mismatch, "E0845");
    REQUIRE(reports.size() == 1);
    CHECK(reports[0]->message ==
          "container_of's pointer is to 'i64', but field 'b' of 'Main.Pair' is 'u8'");
    CHECK(mismatch->sources.text(reports[0]->span) == "raw.container_of<Pair, _>(q, \"b\")");
    REQUIRE(reports[0]->labels.size() == 1);
    CHECK(mismatch->sources.text(reports[0]->labels[0].span) == "var b");
    CHECK(contains(mismatch->diagnostics.render_json(mismatch->sources), "\"code\":\"E0845\""));

    const std::pair<std::string, std::string> cases[] = {
        {"var p = Pair(a: 1, b: 2)\nlet q: *mut Int = &p.a\nlet name: StaticString = \"a\"\n"
         "_ = raw.container_of<Pair, _>(q, name)",
         "E0283"},
        {"var p = Pair(a: 1, b: 2)\nlet q: *mut Int = &p.a\n_ = raw.container_of<Pair, _>(q, "
         "\"c\")",
         "E0283"},
        {"var x = 1\nlet q: *mut Int = &x\n_ = raw.container_of<Int, _>(q, \"a\")", "E0283"},
        {"var x: f64 = 1\n_ = raw.volatile_load<f64>(raw.as_const(&x))", "E0250"},
    };
    for (const auto& [body, code] : cases) {
        CAPTURE(body);
        std::string indented;
        std::istringstream lines(body);
        for (std::string line; std::getline(lines, line);) {
            indented += "    " + line + "\n";
        }
        auto c = raw_program("unsafe module\nimport raw\nstruct Pair { var a: Int; var b: u8 }\n"
                             "func main() -> Int {\n" +
                             indented + "    return 0\n}\n");
        INFO(c->diagnostics.render_text(c->sources));
        CHECK_FALSE(errors(*c, code).empty());
        CHECK(errors(*c, "E0901").empty());
    }
    auto safety = raw_program(R"(import raw
func ohrid(_ pointer: *u32) -> Bool { return raw.is_aligned(pointer, 4) && raw.address(pointer) != 0 }
func bitola(_ address: UInt) -> *mut u32 { return raw.from_address<u32>(address) }
func main() -> Int { return 0 }
)");
    auto unsafe_reports = errors(*safety, "E0210");
    REQUIRE(unsafe_reports.size() == 1);
    CHECK(safety->sources.text(unsafe_reports[0]->span) == "raw.from_address<u32>(address)");
    auto statics = raw_program(R"(unsafe module
import raw
static var ohrid: Int = 1
static let bitola: UInt = raw.address(raw.as_const(&ohrid))
static let skopje: Int = raw.volatile_load<Int>(raw.as_const(&ohrid))
static let tetovo: *mut Int = raw.byte_offset(&ohrid, by: 0)
func main() -> Int { return 0 }
)");
    auto folded = errors(*statics, "E0843");
    REQUIRE(folded.size() == 2);
    CHECK(folded[0]->labels.front().message ==
          "its initializer uses an address as a number, which is fixed only when the program "
          "is loaded");
    CHECK(folded[1]->labels.front().message ==
          "its initializer accesses memory as volatile, an effect outside the program");
    auto process = raw_program(R"(import arm64
import target
func main() -> Int { unsafe { return Int(arm64.read_system_register(.currentel)) } }
)",
                               "arm64-linux");
    CHECK_FALSE(errors(*process, "E0201").empty());
    auto bare = raw_program(R"(import arm64
import target
@export("C", name: "kotor_level")
func kotor_level() -> u64 { unsafe { return arm64.read_system_register(.currentel) } }
)",
                            "arm64-none");
    INFO(bare->diagnostics.render_text(bare->sources));
    CHECK(bare->ok());
}

TEST_CASE("MIR rejects malformed raw address operations", "[raw-address][mir][hardening]") {
    auto c = raw_program(R"(unsafe module
import raw
struct Link { var next: *mut Link }
struct Ohrid { var value: Int; var link: Link }
func main() -> Int {
    var node = Ohrid(value: 67, link: Link(next: nil))
    var word: u32 = 0
    raw.volatile_store<u32>(&word, 1)
    raw.prefetch(raw.as_const(&word))
    let link: *mut Link = &node.link
    return raw.container_of<Ohrid, _>(link, "link").pointee.value
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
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
        [&](auto& m) { find(m, cfg::RawOp::ContainerOf).variant = 67; },
        [&](auto& m) { find(m, cfg::RawOp::ContainerOf).variant = 0; },
        [&](auto& m) {
            auto& in = find(m, cfg::RawOp::ContainerOf);
            in.operands.push_back(in.operands.front());
        },
        [&](auto& m) {
            find(m, cfg::RawOp::VolatileStore).element_type =
                cfg::TypeOperand{mir::builtin(mir::Builtin::F64).value};
        },
        [&](auto& m) { find(m, cfg::RawOp::VolatileStore).operands.pop_back(); },
        [&](auto& m) { find(m, cfg::RawOp::Prefetch).raw = cfg::RawOp::PrefetchWrite; },
        [&](auto& m) { find(m, cfg::RawOp::Prefetch).operands.clear(); },
    };
    for (size_t i = 0; i < mutations.size(); ++i) {
        CAPTURE(i);
        auto module = c->module;
        mutations[i](module);
        Diagnostics diagnostics;
        bool valid = true;
        REQUIRE_NOTHROW(valid = mir::verify(module, diagnostics));
        CHECK_FALSE(valid);
        REQUIRE(diagnostics.has_errors());
        CHECK(diagnostics.all().front().code == "E0901");
        CHECK_FALSE(mir::interpret(module).ok());
    }
}

#ifdef YUGO_HAS_LLVM
namespace {
const std::string mmio = R"(unsafe module
import raw
import arm64
import target
import sync

@export("C", name: "kotor_fill")
func kotor_fill(_ registers: *mut u32, _ count: Int) {
    var i = 0
    while i < count {
        raw.volatile_store<u32>(raw.offset(registers, by: i), u32(truncating: i))
        i += 1
    }
}
@export("C", name: "kotor_sum")
func kotor_sum(_ registers: *u64, _ count: Int) -> u64 {
    var total: u64 = 0
    var i = 0
    while i < count {
        total &+= raw.volatile_load<u64>(raw.offset_const(registers, by: i))
        i += 1
    }
    return total
}
@export("C", name: "kotor_copy")
func kotor_copy(_ to: *mut u8, _ from: *u8, _ count: Int) {
    var i = 0
    while i < count {
        raw.volatile_store<u8>(raw.offset(to, by: i), raw.volatile_load<u8>(raw.offset_const(from, by: i)))
        i += 1
    }
}
@export("C", name: "kotor_pair")
func kotor_pair(_ registers: *mut u32) -> u32 {
    raw.volatile_store<u32>(registers, 1)
    raw.volatile_store<u32>(raw.offset(registers, by: 1), 2)
    raw.volatile_store<u16>(raw.cast<u32, u16>(registers), 3)
    arm64.dmb(.ish)
    sync.compiler_fence(.sequentially_consistent)
    let base = raw.as_const(registers)
    return raw.volatile_load<u32>(base) &+ raw.volatile_load<u32>(raw.offset_const(base, by: 1))
}
@export("C", name: "kotor_address")
func kotor_address(_ register: *mut u32) -> UInt {
    let moved = raw.with_address(register, raw.address(raw.as_const(register)) & ~UInt(63))
    return raw.address(raw.as_const(raw.from_address<u32>(raw.address(raw.as_const(moved)))))
}
@export("C", name: "kotor_system")
func kotor_system(_ buffer: UInt) -> u64 {
    let level = arm64.read_system_register(.currentel)
    arm64.clean_invalidate_data_cache(buffer)
    arm64.dsb(.sy)
    arm64.invalidate_tlb_all()
    arm64.dsb(.ish)
    arm64.isb()
    arm64.write_system_register(.vbar_el1, level)
    arm64.wait_for_event()
    arm64.send_event()
    arm64.invalidate_all_instruction_caches()
    return level >> 2
}
)";
}

TEST_CASE("volatile accesses stay plain loads and stores a hypervisor can emulate",
          "[raw-address][native]") {
    auto c = raw_program(mmio, "arm64-none");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        CAPTURE(optimization);
        auto ir = emitted(*c, OutputKind::LLVM, optimization);
        CHECK(contains(ir, "ldr ${0:w}, [$1]"));
        CHECK(contains(ir, "strb ${0:w}, [$1]"));
        CHECK(contains(ir, "strh ${0:w}, [$1]"));
        CHECK(contains(ir, "ldr $0, [$1]"));
        CHECK(contains(ir, "fence syncscope(\"singlethread\") seq_cst"));
        CHECK(contains(ir, "ptrtoint"));
        if (optimization == 0) {
            CHECK(contains(ir, "inttoptr"));
            CHECK(contains(ir, "call void @llvm.aarch64.dsb(i32 15)"));
        } else {
            CHECK(contains(ir, "call void @llvm.aarch64.dmb(i32 11)"));
        }
#ifdef YUGO_TEST_OBJDUMP
        auto object = emitted(*c, OutputKind::Object, optimization);
        TempDirectory sarajevo;
        auto path = sarajevo.path() / "kotor.o";
        std::string error;
        REQUIRE(write_file(path, object, error));
        auto listed = run_process({YUGO_TEST_OBJDUMP, "-d", "--no-show-raw-insn", path.string()});
        REQUIRE(listed.ok());
        // No pair or writeback forms (an emulated MMIO access needs ISV); the frame's own
        // stack accesses through sp may use them.
        std::istringstream lines(listed.out);
        for (std::string line; std::getline(lines, line);) {
            bool paired = std::regex_search(line, std::regex(R"(\t(ldp|stp)\t)"));
            bool writeback = std::regex_search(line, std::regex(R"(\]!|\], #)"));
            if ((paired || writeback) && !contains(line, "[sp")) {
                FAIL_CHECK(line);
            }
        }
        for (auto instruction :
             {"mrs\tx", "dc\tcivac", "tlbi\tvmalle1", "msr\tVBAR_EL1", "wfe", "sev", "ic\tiallu"}) {
            CAPTURE(instruction);
            CHECK(contains(listed.out, instruction));
        }
        CHECK(contains(listed.out, "CurrentEL"));
#endif
    }
}
#endif
