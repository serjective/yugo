#include "collection_support.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>
#include <regex>
#include <sstream>

using namespace yugo;

namespace {
std::unique_ptr<Compilation> built(std::string source, std::string triple = {}) {
    CompileOptions options;
    options.load_module = collection_test::library;
    if (!triple.empty()) {
        options.target.triple = std::move(triple);
        return compile({{"mmio.yugo", std::move(source)}}, options);
    }
    return compile_for_host({{"mmio.yugo", std::move(source)}}, options);
}
bool contains(std::string_view text, std::string_view part) {
    return text.find(part) != std::string_view::npos;
}
const Diagnostic* first_error(const Compilation& c) {
    for (const auto& d : c.diagnostics.all()) {
        if (d.severity == Severity::Error) {
            return &d;
        }
    }
    return nullptr;
}
#ifdef YUGO_HAS_LLVM
std::string emitted(Compilation& c, OutputKind kind, unsigned optimization) {
    auto output = emit_llvm(c.module, c.sources, c.diagnostics, {kind, optimization, true});
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(output.success);
    return output.bytes;
}
std::vector<std::string> instructions(const std::string& assembly, const std::string& symbol) {
    std::vector<std::string> result;
    std::istringstream lines(assembly);
    std::string line;
    bool inside = false;
    while (std::getline(lines, line)) {
        if (line == symbol + ":") {
            inside = true;
            continue;
        }
        if (!inside) {
            continue;
        }
        if (line.starts_with(".Lfunc_end") ||
            (!line.empty() && !std::isspace(static_cast<unsigned char>(line[0])) &&
             line.back() == ':' && line[0] != 'L' && line[0] != '.')) {
            break;
        }
        auto first = line.find_first_not_of(" \t");
        if (first == std::string::npos || line[first] == '.' || line[first] == '/' ||
            !std::isspace(static_cast<unsigned char>(line[0]))) {
            continue;
        }
        result.push_back(line.substr(first));
    }
    return result;
}
std::string body(const std::string& ir, const std::string& symbol) {
    auto start = ir.find("@" + symbol + "(");
    while (start != std::string::npos && ir.rfind("define", start) < ir.rfind('\n', start)) {
        start = ir.find("@" + symbol + "(", start + 1);
    }
    REQUIRE(start != std::string::npos);
    auto end = ir.find("\n}\n", start);
    return ir.substr(start, end - start);
}
std::vector<std::string> callees(const std::string& code) {
    std::vector<std::string> result;
    std::regex call(R"(call [^@\n]*@([\w.$]+)\()");
    for (auto it = std::sregex_iterator(code.begin(), code.end(), call);
         it != std::sregex_iterator(); ++it) {
        if (!(*it)[1].str().starts_with("llvm.")) {
            result.push_back((*it)[1].str());
        }
    }
    return result;
}
#endif

const std::string tirana = R"(import mmio
@export("C", name: "kotor_read8") func kotor_read8(_ a: UInt) -> u8 { unsafe { return mmio.Register<u8, mmio.ReadOnly, mmio.Direct>.at(mmio.VirtAddr(value: a)).read() } }
@export("C", name: "kotor_read16") func kotor_read16(_ a: UInt) -> u16 { unsafe { return mmio.Register<u16, mmio.ReadOnly, mmio.Direct>.at(mmio.VirtAddr(value: a)).read() } }
@export("C", name: "kotor_read32") func kotor_read32(_ a: UInt) -> u32 { unsafe { return mmio.Register<u32, mmio.ReadOnly, mmio.Direct>.at(mmio.VirtAddr(value: a)).read() } }
@export("C", name: "kotor_read64") func kotor_read64(_ a: UInt) -> u64 { unsafe { return mmio.Register<u64, mmio.ReadOnly, mmio.Direct>.at(mmio.VirtAddr(value: a)).read() } }
@export("C", name: "kotor_write8") func kotor_write8(_ a: UInt, _ v: u8) { unsafe { mmio.Register<u8, mmio.WriteOnly, mmio.Direct>.at(mmio.VirtAddr(value: a)).write(v) } }
@export("C", name: "kotor_write16") func kotor_write16(_ a: UInt, _ v: u16) { unsafe { mmio.Register<u16, mmio.WriteOnly, mmio.Direct>.at(mmio.VirtAddr(value: a)).write(v) } }
@export("C", name: "kotor_write32") func kotor_write32(_ a: UInt, _ v: u32) { unsafe { mmio.Register<u32, mmio.WriteOnly, mmio.Direct>.at(mmio.VirtAddr(value: a)).write(v) } }
@export("C", name: "kotor_write64") func kotor_write64(_ a: UInt, _ v: u64) { unsafe { mmio.Register<u64, mmio.WriteOnly, mmio.Direct>.at(mmio.VirtAddr(value: a)).write(v) } }
func uart() -> mmio.Block<mmio.Direct> {
    unsafe { return mmio.Block<mmio.Direct>.at(mmio.VirtAddr(value: 0x0900_0000), size: 0x1000) }
}
@export("C", name: "kotor_flags") func kotor_flags() -> u32 { return uart().register<u32, mmio.ReadOnly>(0x18).read() }
@export("C", name: "kotor_modify") func kotor_modify() {
    uart().register<u32, mmio.ReadWrite>(0x30).modify({ [] safe consuming (value: inout u32) -> () in value |= 0x43 })
}
@export("C", name: "kotor_clear") func kotor_clear() { uart().register<u16, mmio.WriteOneToClear>(0x44).clear(0x67) }
)";
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("Direct registers compile to one access of their width", "[mmio][codegen]") {
    auto c = built(tirana, "arm64-none");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto assembly = emitted(*c, OutputKind::Assembly, 2);
    struct Access {
        std::string symbol, instruction;
        int memory;
    };
    for (const auto& kotor :
         {Access{"kotor_read8", "ldrb\tw0, [x0]", 1}, Access{"kotor_read16", "ldrh\tw0, [x0]", 1},
          Access{"kotor_read32", "ldr\tw0, [x0]", 1}, Access{"kotor_read64", "ldr\tx0, [x0]", 1},
          Access{"kotor_write8", "strb\tw1, [x0]", 1}, Access{"kotor_write16", "strh\tw1, [x0]", 1},
          Access{"kotor_write32", "str\tw1, [x0]", 1}, Access{"kotor_write64", "str\tx1, [x0]", 1},
          Access{"kotor_flags", "ldr\tw0, [x", 1}, Access{"kotor_modify", "str\tw", 2},
          Access{"kotor_clear", "strh\tw", 1}}) {
        CAPTURE(kotor.symbol);
        auto code = instructions(assembly, kotor.symbol);
        INFO(assembly.substr(assembly.find(kotor.symbol + ":"), 400));
        CHECK(std::any_of(code.begin(), code.end(), [&](const std::string& instruction) {
            return instruction.starts_with(kotor.instruction);
        }));
        int memory = 0;
        for (const auto& instruction : code) {
            CHECK_FALSE(instruction.starts_with("bl"));
            memory += instruction.starts_with("ld") || instruction.starts_with("st");
        }
        CHECK(memory == kotor.memory);
        CHECK(code.back() == "ret");
    }
    auto ir = emitted(*c, OutputKind::LLVM, 0);
    for (const auto& [symbol, access] : {std::pair{"kotor_read8", "\"ldrb ${0:w}, [$1]\""},
                                         {"kotor_read16", "\"ldrh ${0:w}, [$1]\""},
                                         {"kotor_read32", "\"ldr ${0:w}, [$1]\""},
                                         {"kotor_read64", "\"ldr $0, [$1]\""},
                                         {"kotor_write8", "\"strb ${0:w}, [$1]\""},
                                         {"kotor_write16", "\"strh ${0:w}, [$1]\""},
                                         {"kotor_write32", "\"str ${0:w}, [$1]\""},
                                         {"kotor_write64", "\"str $0, [$1]\""},
                                         {"kotor_flags", "\"ldr ${0:w}, [$1]\""},
                                         {"kotor_clear", "\"strh ${0:w}, [$1]\""}}) {
        CAPTURE(symbol);
        auto code = body(ir, symbol);
        CHECK(contains(code, access));
        for (const auto& callee : callees(code)) {
            CAPTURE(callee);
            CHECK((callee == "yugo_env_trap" || callee.starts_with("yugo_Main_uart_")));
        }
    }
}

TEST_CASE("ordering helpers are one barrier each", "[mmio][codegen]") {
    const std::string source = R"(import mmio
@export("C", name: "kotor_doorbell") func kotor_doorbell() { mmio.dma_write_barrier() }
@export("C", name: "kotor_complete") func kotor_complete() { mmio.dma_read_barrier() }
@export("C", name: "kotor_settle") func kotor_settle() { mmio.device_barrier() }
)";
    for (auto triple : {"arm64-none", "arm64-macos"}) {
        CAPTURE(triple);
        CompileOptions options;
        options.load_module = collection_test::library;
        options.target.triple = triple;
        auto c = compile({{"mmio.yugo", source}}, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        for (unsigned optimization : {0u, 2u}) {
            CAPTURE(optimization);
            auto assembly = emitted(*c, OutputKind::Assembly, optimization);
            auto prefix = std::string(triple) == "arm64-macos" ? "_" : "";
            for (const auto& [symbol, barrier] : {std::pair{"kotor_doorbell", "dmb\toshst"},
                                                  {"kotor_complete", "dmb\toshld"},
                                                  {"kotor_settle", "dsb\tsy"}}) {
                CAPTURE(symbol);
                auto code = instructions(assembly, prefix + std::string(symbol));
                CHECK(std::count(code.begin(), code.end(), barrier) == 1);
            }
        }
    }
}
#endif

TEST_CASE("register access kinds are checked where registers are used", "[mmio][diagnostics]") {
    const std::string prefix = R"(import mmio
func plovdiv() -> mmio.Block<mmio.Recorder> {
    unsafe { return mmio.Block<mmio.Recorder>.at(mmio.VirtAddr(value: 0x4300_0000), size: 0x100) }
}
func main() {
)";
    struct Case {
        std::string statement, method, requirement, unmet;
    };
    for (const auto& kotor : {
             Case{"plovdiv().register<u32, mmio.ReadOnly>(0x18).write(67)", "write",
                  "Access: Writable", "'mmio.ReadOnly' does not conform to mmio.Writable"},
             Case{"_ = plovdiv().register<u8, mmio.WriteOnly>(0).read()", "read",
                  "Access: Readable", "'mmio.WriteOnly' does not conform to mmio.Readable"},
             Case{"plovdiv().register<u32, mmio.ReadWriteEffects>(0).modify({ [] safe consuming "
                  "(value: inout u32) -> () in value |= 1 })",
                  "modify", "Access: Modifiable",
                  "'mmio.ReadWriteEffects' does not conform to mmio.Modifiable"},
             Case{"plovdiv().register<u32, mmio.WriteOneToClear>(0x44).write(67)", "write",
                  "Access: Writable", "'mmio.WriteOneToClear' does not conform to mmio.Writable"},
             Case{"plovdiv().register<u32, mmio.ReadWrite>(0x44).clear(67)", "clear",
                  "Access: Clearable", "'mmio.ReadWrite' does not conform to mmio.Clearable"},
         }) {
        CAPTURE(kotor.statement);
        auto c = built(prefix + "    " + kotor.statement + "\n}\n");
        INFO(c->diagnostics.render_text(c->sources));
        auto error = first_error(*c);
        REQUIRE(error);
        CHECK(error->code == "E0254");
        CHECK(c->diagnostics.error_count() == 1);
        CHECK(contains(error->message, "'" + kotor.method + "' requires '" + kotor.requirement +
                                           "', which 'mmio.Register<"));
        CHECK(c->sources.file(error->span.file).name == "mmio.yugo");
        CHECK(contains(c->sources.text(error->span), "." + kotor.method));
        REQUIRE(error->labels.size() == 1);
        CHECK(error->labels[0].message == "required by this extension");
        CHECK(c->sources.file(error->labels[0].span.file).name.ends_with("mmio/register.yugo"));
        CHECK(error->notes == std::vector<std::string>{kotor.unmet});
        CHECK(contains(c->diagnostics.render_json(c->sources), "\"E0254\""));
    }
    auto floating = built(prefix + "    _ = plovdiv().register<f32, mmio.ReadOnly>(0)\n}\n");
    REQUIRE(first_error(*floating));
    CHECK(first_error(*floating)->code == "E0250");
    CHECK(first_error(*floating)->message ==
          "'f32' does not satisfy AtomicValue (an integer, Bool or raw pointer)");
    CHECK(floating->sources.text(first_error(*floating)->span) == "f32");
    auto signed_value = built(prefix + "    _ = plovdiv().register<i32, mmio.ReadOnly>(0)\n}\n");
    REQUIRE(first_error(*signed_value));
    CHECK(first_error(*signed_value)->code == "E0250");
    auto safe = built(prefix + "    _ = mmio.Register<u32, mmio.ReadOnly, mmio.Direct>.at("
                               "mmio.VirtAddr(value: 0x67))\n    _ = mmio.Block<mmio.Direct>.at("
                               "mmio.VirtAddr(value: 0x67), size: 4)\n}\n");
    CHECK(safe->diagnostics.error_count() == 2);
    for (const auto& d : safe->diagnostics.all()) {
        CHECK(d.code == "E0210");
    }
}

TEST_CASE("bit fields that do not fit are refused where they are used", "[mmio][diagnostics]") {
    struct Case {
        std::string call, message;
    };
    for (const auto& ohrid :
         {Case{"bits.Field<30, 4>.get(u32(67))",
               "the bits.Field does not fit its register type: OFFSET + WIDTH exceeds its bit "
               "width"},
          Case{"bits.Field<0, 64>.mask<u32>()",
               "the bits.Field does not fit its register type: OFFSET + WIDTH exceeds its bit "
               "width"},
          Case{"bits.Field<8, 1>.set(u8(0), to: 1)",
               "the bits.Field does not fit its register type: OFFSET + WIDTH exceeds its bit "
               "width"},
          Case{"bits.Field<3, 0>.get(u64(67))", "a bits.Field needs a width of at least 1"}}) {
        CAPTURE(ohrid.call);
        auto c = built("import bits\nfunc main() -> Int {\n    let x = " + ohrid.call +
                       "\n    return Int(x)\n}\n");
        INFO(c->diagnostics.render_text(c->sources));
        auto error = first_error(*c);
        REQUIRE(error);
        CHECK(error->code == "E0354");
        CHECK(error->message == ohrid.message);
        REQUIRE(error->labels.size() == 2);
        CHECK(error->labels[0].message == "requested by this staged instantiation");
        CHECK(c->sources.file(error->labels[0].span.file).name.ends_with("bits/field.yugo"));
        CHECK(error->labels[1].message == "requested by this instantiation");
        CHECK(c->sources.file(error->labels[1].span.file).name == "mmio.yugo");
        CHECK(c->sources.text(error->labels[1].span) == ohrid.call);
    }
    auto fits = built("import bits\nfunc main() -> Int {\n    return Int(bits.Field<0, 64>.get("
                      "u64(67)) + bits.Field<63, 1>.get(u64(0)) + u64(bits.Field<7, 1>.get(u8(0))))"
                      "\n}\n");
    INFO(fits->diagnostics.render_text(fits->sources));
    REQUIRE(fits->ok());
    CHECK(mir::interpret(fits->module).result == 67);
}
