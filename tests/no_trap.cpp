#include "collection_support.h"
#include "lsp_support.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/mir.h"
#include <catch2/catch_test_macros.hpp>
#include <map>
#include <regex>
#include <set>
#include <sstream>

using namespace yugo;

namespace {
std::unique_ptr<Compilation> built(std::string source, std::string triple = "arm64-none",
                                   Profile profile = Profile::Debug) {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.max_errors = 100;
    options.target.triple = std::move(triple);
    options.profile = profile;
    return compile({{"kotor.yugo", std::move(source)}}, options);
}
std::vector<const Diagnostic*> coded(const Compilation& c, std::string_view code) {
    std::vector<const Diagnostic*> result;
    for (const auto& d : c.diagnostics.all()) {
        if (d.code == code) {
            result.push_back(&d);
        }
    }
    return result;
}
bool contains(std::string_view text, std::string_view part) {
    return text.find(part) != std::string_view::npos;
}
std::string handler(std::string_view body, std::string_view prelude = "") {
    return "import bits\nimport core\nimport raw\n" + std::string(prelude) +
           "\n@no_trap\nunsafe func kotor_handler(_ x: "
           "u64, _ y: u64, _ i: Int, _ s: ReadSpan<u8>) -> u64 {\n" +
           std::string(body) + "\n}\n";
}
}

TEST_CASE("every trap site reached from @no_trap is E0852", "[no-trap][diagnostics]") {
    struct Case {
        std::string body, message;
    };
    const std::string prelude = R"(static var kotor_table: [u64; 16] = zeroed
@extern("C", name: "kotor_foreign") unsafe func kotor_foreign() -> u64
@extern("C", name: "kotor_callback") unsafe func kotor_callback() -> (u64) -> u64
struct KotorGuard {
    var count: u64
    deinit { self.count += 1 }
}
func kotor_same(_ v: u64) -> u64 { return v })";
    for (const auto& ohrid : {
             Case{"    return x + 1", "this addition may trap (integer overflow)"},
             Case{"    return x - y", "this subtraction may trap (integer overflow)"},
             Case{"    return x * y", "this multiplication may trap (integer overflow)"},
             Case{"    return u64(-i)", "this negation may trap (integer overflow)"},
             Case{"    return x / y", "this division may trap (division by zero or overflow)"},
             Case{"    return x % y", "this remainder may trap (division by zero or overflow)"},
             Case{"    return x << y", "this shift may trap (a shift count outside the width)"},
             Case{"    return u64(u8(x))", "this conversion may trap (a conversion out of range)"},
             Case{"    return kotor_table[i]",
                  "this index may trap (an index or slice out of bounds)"},
             Case{"    return u64(s[i])", "this index may trap (an index or slice out of bounds)"},
             Case{"    return u64(s[1..<i].count)",
                  "this slice may trap (an index or slice out of bounds)"},
             Case{"    assert(x > 0)\n    return x", "this assertion may trap"},
             Case{"    return kotor_foreign()",
                  "this call may trap (a foreign function not declared @no_trap)"},
             Case{"    let f = kotor_callback()\n    return f(x)",
                  "this call may trap (a call whose target cannot be checked)"},
             Case{"    _ = raw.is_aligned(raw.as_const(&kotor_table[0]), UInt(x))\n    return x",
                  "this alignment test may trap (an argument outside the operation's domain)"},
             Case{"    return bits.Field<0, 8>.set(x, to: y)",
                  "'bits.Field.set' may trap (an assertion, panic or trap)"},
             Case{"    let kept = KotorGuard(count: x)\n    return kept.count",
                  "this addition may trap (integer overflow)"},
         }) {
        CAPTURE(ohrid.body);
        auto c = built(handler(ohrid.body, prelude));
        INFO(c->diagnostics.render_text(c->sources));
        auto errors = coded(*c, "E0852");
        REQUIRE(!errors.empty());
        auto site = std::find_if(errors.begin(), errors.end(), [&](const Diagnostic* d) {
            return contains(d->message, ohrid.message);
        });
        REQUIRE(site != errors.end());
        CHECK(contains((*site)->message, "in code reached from a @no_trap function"));
        REQUIRE(!(*site)->labels.empty());
        CHECK(contains((*site)->labels.back().message,
                       "reached from @no_trap function Main.kotor_handler"));
        CHECK(!(*site)->notes.empty());
    }
    auto chained = built(handler("    return kotor_step(x)",
                                 "func kotor_step(_ v: u64) -> u64 { return kotor_more(v) }\n"
                                 "func kotor_more(_ v: u64) -> u64 { return v + 67 }"));
    auto errors = coded(*chained, "E0852");
    REQUIRE(errors.size() == 1);
    CHECK(chained->sources.text(errors[0]->span) == "v + 67");
    REQUIRE(errors[0]->labels.size() == 3);
    CHECK(errors[0]->labels[0].message == "called from Main.kotor_step");
    CHECK(errors[0]->labels[1].message == "called from Main.kotor_handler");
    CHECK(errors[0]->notes.back() == "write '&+', '&-' or '&*' to wrap, or use core.checked_add "
                                     "and its relatives to handle overflow");
    CHECK(contains(chained->diagnostics.render_json(chained->sources), "\"E0852\""));
    auto callback = built(handler("    return kotor_lock.with({ [x] (count: inout u64) -> u64 in\n"
                                  "        count += x\n        return count\n    })",
                                  "import bare\nstatic let kotor_lock: bare.SpinLock<u64> = "
                                  "bare.spin_lock(u64(0))"));
    errors = coded(*callback, "E0852");
    REQUIRE(errors.size() == 1);
    CHECK(callback->sources.text(errors[0]->span) == "count += x");
    std::string many;
    for (int k = 0; k < 40; ++k) {
        many += "    kotor_table[" + std::to_string(k % 16) + "] = x + " + std::to_string(k) + "\n";
    }
    auto flood = built(handler(many + "    return x", prelude));
    CHECK(coded(*flood, "E0852").size() == 32);
}

TEST_CASE("calls through function values and any values are followed", "[no-trap]") {
    const std::string prelude = R"(struct KotorOps {
    let value: (u64) -> u64
}
func kotor_double(_ v: u64) -> u64 { return v &* 2 }
func kotor_add(_ v: u64) -> u64 { return v + 67 }
static let kotor_ops: KotorOps = KotorOps(value: kotor_double)
protocol KotorDevice {
    func read() -> u64
}
struct KotorUart: KotorDevice {
    func read() -> u64 { return 67 }
}
struct KotorTimer: KotorDevice {
    var ticks: u64
    func read() -> u64 { return self.ticks + 1 }
}
func kotor_poll(_ device: Ref<any KotorDevice>) -> u64 {
    return device.pointee.read()
})";
    const std::string body = "    let uart = KotorUart()\n"
                             "    return kotor_ops.value(x) &+ "
                             "kotor_poll(Ref<any KotorDevice>(borrow uart))";
    auto accepted = built(handler(body, prelude));
    INFO(accepted->diagnostics.render_text(accepted->sources));
    CHECK(coded(*accepted, "E0852").empty());
    auto widened = built(handler(body, prelude + R"(
static let kotor_more: KotorOps = KotorOps(value: kotor_add)
func kotor_other() -> u64 {
    let timer = KotorTimer(ticks: 1)
    return kotor_poll(Ref<any KotorDevice>(borrow timer))
})"));
    auto errors = coded(*widened, "E0852");
    REQUIRE(errors.size() == 2);
    CHECK(widened->sources.text(errors[0]->span) == "v + 67");
    REQUIRE(!errors[0]->labels.empty());
    CHECK(errors[0]->labels[0].message ==
          "called from Main.kotor_handler through a function value");
    CHECK(widened->sources.text(errors[1]->span) == "self.ticks + 1");
    REQUIRE(!errors[1]->labels.empty());
    CHECK(errors[1]->labels[0].message == "called from Main.kotor_poll through an 'any' value");
    auto nil = built(
        handler("    var g: (u64) -> u64 = nil\n    g = kotor_double\n    return g(x)", prelude));
    errors = coded(*nil, "E0852");
    REQUIRE(errors.size() == 1);
    CHECK(errors[0]->message == "this call may trap (a nil function value) in code reached from "
                                "a @no_trap function");
    for (const auto& exposing : {
             std::string("static var kotor_slot: (u64) -> u64 = kotor_double\n"
                         "func kotor_peek() -> u64 {\n"
                         "    unsafe { return raw.read_copy<(u64) -> u64>("
                         "raw.as_const(&kotor_slot))(1) }\n}"),
             std::string("@export(\"C\", name: \"kotor_register\")\n"
                         "unsafe func kotor_register(_ h: (u64) -> u64) -> u64 { return 67 }"),
         }) {
        CAPTURE(exposing);
        auto exposed = built(handler("    return kotor_ops.value(x)", prelude + "\n" + exposing));
        INFO(exposed->diagnostics.render_text(exposed->sources));
        errors = coded(*exposed, "E0852");
        REQUIRE(errors.size() == 1);
        CHECK(contains(errors[0]->message, "(a call whose target cannot be checked)"));
        CHECK(contains(errors[0]->notes.back(), "can come from foreign code or raw memory"));
    }
}

TEST_CASE("process builds count the runtime and coroutines as trap sites", "[no-trap]") {
    CompileOptions options;
    options.load_module = collection_test::library;
    auto c = compile_for_host({{"kotor.yugo", R"(import core
@extern("C") unsafe func getpid() -> i32
func kotor_seed() -> i32 {
    unsafe {
        return getpid()
    }
}
let kotor_pid: i32 = kotor_seed()
func kotor_lines() -> yields Int {
    yield 67
}
@no_trap
func kotor_hosted(_ x: Int) -> Int {
    print(x)
    var total = Int(kotor_pid)
    for value in kotor_lines() {
        total &+= value
    }
    return total
}
func main() {
    print(kotor_hosted(67))
}
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    auto errors = coded(*c, "E0852");
    REQUIRE(errors.size() == 3);
    CHECK(errors[0]->message == "this coroutine may trap (a coroutine's state check) in code "
                                "reached from a @no_trap function");
    CHECK(c->sources.text(errors[1]->span) == "print(x)");
    CHECK(contains(errors[1]->message, "may trap (the runtime, which may stop the program)"));
    CHECK(std::any_of(errors[1]->notes.begin(), errors[1]->notes.end(),
                      [](const auto& note) { return contains(note, "it may also trap on"); }));
    CHECK(errors[2]->message == "this global, initialized at run time, may trap (the runtime, "
                                "which may stop the program) in code reached from a @no_trap "
                                "function");
}

TEST_CASE("a consumed closure is followed", "[no-trap]") {
    CompileOptions options;
    options.load_module = collection_test::library;
    auto c = compile_for_host({{"kotor.yugo", R"(import core
@no_trap
func kotor_once(_ once: Unique<any CallOnce<() -> Int>>) -> Int {
    return (consume once)()
}
func main() -> Int {
    let concrete = core.unique({ [n = 66] consuming () -> Int in return n + 1 })
    return kotor_once(Unique<any CallOnce<() -> Int>>(consume concrete))
}
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    auto errors = coded(*c, "E0852");
    auto addition = std::find_if(errors.begin(), errors.end(), [&](const Diagnostic* d) {
        return c->sources.text(d->span) == "n + 1";
    });
    REQUIRE(addition != errors.end());
    const auto& labels = (*addition)->labels;
    CHECK(std::any_of(labels.begin(), labels.end(), [](const Label& label) {
        return label.message == "called from Main.kotor_once through an 'any' value";
    }));
}

TEST_CASE("code that never traps compiles under @no_trap", "[no-trap]") {
    const std::string prelude = R"(import bare
static var kotor_table: [u64; 16] = zeroed
@no_trap @extern("C", name: "kotor_quiet") unsafe func kotor_quiet() -> u64
static let kotor_lock: bare.SpinLock<u64> = bare.spin_lock(u64(0)))";
    auto c = built(handler(R"(    var total = x &+ y &* 3 &- 1
    total = total / 67 &+ 0 &+ (total % 16) &+ (total >> 3) &+ (total << (y & 63))
    total &+= u64(truncating: i) &+ u64(u8(truncating: x))
    total &+= kotor_table[3] &+ kotor_table[Int(truncating: x & 15)] &+ kotor_table[i & 15]
    for value in kotor_table {
        total &+= value
    }
    for byte in s {
        total &+= u64(byte)
    }
    total &+= kotor_quiet()
    total &+= bits.Field<4, 4>.get(x) &+ bits.to_big(y)
    total &+= kotor_lock.with({ [total] (count: inout u64) -> u64 in
        count &+= total
        return count
    })
    switch total & 3 {
        case 0: return total
        default: return total &- 1
    })",
                           prelude));
    INFO(c->diagnostics.render_text(c->sources));
    CHECK(coded(*c, "E0852").empty());
    CHECK(c->ok());
    for (auto profile : {Profile::Debug, Profile::Release}) {
        CAPTURE(int(profile));
        auto wrapping = built(handler("    return x &+ 1"), "arm64-none", profile);
        CHECK(coded(*wrapping, "E0852").empty());
        auto ordinary = built(handler("    return x + 1"), "arm64-none", profile);
        CHECK(coded(*ordinary, "E0852").size() == 1);
    }
}

TEST_CASE("loops over a FixedVector never trap", "[no-trap]") {
    const std::string prelude = R"(import bare
static var kotor_ring: bare.FixedVector<u64, 8> = bare.FixedVector<u64, 8>.empty())";
    auto loops = built(handler(R"(    var total = x
    for value in kotor_ring {
        total &+= value
    }
    for value in inout kotor_ring {
        value.pointee &+= y
    }
    return total)",
                               prelude));
    INFO(loops->diagnostics.render_text(loops->sources));
    CHECK(coded(*loops, "E0852").empty());
    CHECK(loops->ok());
    auto indexed = built(handler("    return kotor_ring[i]", prelude));
    CHECK_FALSE(coded(*indexed, "E0852").empty());
}

TEST_CASE("drops of moved-out values run no destructor", "[no-trap]") {
    const std::string prelude = R"(import bare
struct Kars {
    let n: Int
    deinit { assert(self.n != 67) }
}
@no_trap func forward(_ k: Kars) -> Optional<Kars> { return .some(consume k) }
@no_trap func push(_ v: inout bare.FixedVector<Kars, 2>, _ k: Kars) -> Result<(), Kars> {
    return v.push(consume k)
})";
    auto moved = built(prelude + "\nfunc main() {}\n");
    INFO(moved->diagnostics.render_text(moved->sources));
    CHECK(coded(*moved, "E0852").empty());
    auto dropped =
        built(prelude + "\n@no_trap func drops(_ k: Kars) { drop(k) }\nfunc main() {}\n");
    CHECK(coded(*dropped, "E0852").size() == 1);
}

TEST_CASE("byte comparisons never trap and a search's start is a site", "[no-trap][bytes]") {
    auto compared =
        built(handler("    if core.bytes_equal(s, s) && core.compare_bytes(s, s) == 0 {\n"
                      "        return x\n    }\n    return y"));
    INFO(compared->diagnostics.render_text(compared->sources));
    CHECK(coded(*compared, "E0852").empty());
    CHECK(compared->ok());
    auto searched = built(handler("    return u64(truncating: core.find_byte(s, 10) ?? 0)"));
    auto errors = coded(*searched, "E0852");
    REQUIRE(errors.size() == 1);
    CHECK(contains(errors[0]->message, "core.find_byte"));
}

TEST_CASE("the environment's memory functions are followed", "[no-trap]") {
    const std::string memcpy = R"(@export("C", name: "memcpy")
unsafe func kotor_memcpy(_ to: *mut u8, _ from: *u8, _ count: UInt) -> *mut u8 {
    var i: UInt = 0
    while i < count {
        to[Int(truncating: i)] = from[Int(truncating: i)]
        i += 1
    }
    return to
})";
    auto trapping = built(handler("    return x &+ 1", memcpy));
    INFO(trapping->diagnostics.render_text(trapping->sources));
    auto errors = coded(*trapping, "E0852");
    REQUIRE(errors.size() == 1);
    CHECK(trapping->sources.text(errors[0]->span) == "i += 1");
    REQUIRE(!errors[0]->labels.empty());
    CHECK(errors[0]->labels[0].message ==
          "called implicitly from Main.kotor_handler (a copy, fill or comparison)");
    auto wrapping = memcpy;
    wrapping.replace(wrapping.find("i += 1"), 6, "i &+= 1");
    CHECK(coded(*built(handler("    return x &+ 1", wrapping)), "E0852").empty());
    CHECK(coded(*built(handler("    return x &+ 1")), "E0852").empty());
}

TEST_CASE("every call into the library is reported", "[no-trap]") {
    auto c = built(
        handler("    let a = bits.Field<0, 8>.set(x, to: y)\n"
                "    let b = bits.Field<0, 8>.set(a, to: y)\n    return kotor_more(b)",
                "func kotor_more(_ v: u64) -> u64 { return bits.Field<0, 8>.set(v, to: 67) }"));
    INFO(c->diagnostics.render_text(c->sources));
    auto errors = coded(*c, "E0852");
    REQUIRE(errors.size() == 3);
    std::set<std::string> calls;
    for (const auto* error : errors) {
        CHECK(contains(error->message, "'bits.Field.set' may trap (an assertion, panic or trap)"));
        calls.insert(std::string(c->sources.text(error->span)));
    }
    CHECK(calls == std::set<std::string>{"bits.Field<0, 8>.set(x, to: y)",
                                         "bits.Field<0, 8>.set(a, to: y)",
                                         "bits.Field<0, 8>.set(v, to: 67)"});
    auto destroyed = built(handler("    let link = bare.Link.unlinked()\n"
                                   "    _ = link.is_linked()\n    return x",
                                   "import bare"));
    INFO(destroyed->diagnostics.render_text(destroyed->sources));
    errors = coded(*destroyed, "E0852");
    REQUIRE(errors.size() == 1);
    CHECK(contains(errors[0]->message, "bare.Link"));
    CHECK(contains(errors[0]->message, "may trap (an assertion, panic or trap)"));
}

TEST_CASE("integers format into a FixedString without traps", "[no-trap]") {
    auto c = built(handler("    var line = bare.FixedString<96>.empty()\n"
                           "    _ = line.append(\"kotor tick \")\n"
                           "    _ = line.write(x)\n    _ = line.write(i)\n"
                           "    _ = line.write(core.hex(x))\n    _ = line.write(core.binary(i))\n"
                           "    _ = line.write(u8(truncating: x))\n"
                           "    return u64(truncating: line.bytes().count)",
                           "import bare"));
    INFO(c->diagnostics.render_text(c->sources));
    CHECK(coded(*c, "E0852").empty());
    CHECK(c->ok());
}

TEST_CASE("@no_trap is a function attribute", "[no-trap][diagnostics]") {
    for (const auto& [source, message] :
         {std::pair{"@no_trap struct Kotor {}", "@no_trap applies to functions"},
          {"@no_trap(1) func kotor() {}", "@no_trap takes no arguments"},
          {"@no_trap @no_trap func kotor() {}", "@no_trap is given more than once"}}) {
        CAPTURE(source);
        auto c = built(source);
        auto errors = coded(*c, "E0844");
        REQUIRE(!errors.empty());
        CHECK(errors[0]->message == message);
    }
}

TEST_CASE("the language server publishes E0852", "[no-trap]") {
    lsp_test::Client ohrid(lsp_test::options());
    ohrid.initialize();
    const std::string document = "untitled:kotor";
    ohrid.open(document, "@no_trap\nfunc kotor_add(_ x: Int) -> Int {\n    return x + 67\n}\n");
    ohrid.settle();
    auto published = ohrid.diagnostics(document);
    REQUIRE(published);
    auto codes = lsp_test::error_codes(*published);
    CHECK(std::find(codes.begin(), codes.end(), "E0852") != codes.end());
}

#ifdef YUGO_HAS_LLVM
namespace {
std::set<std::string> trapping_functions(const std::string& ir) {
    std::map<std::string, std::string> strings;
    std::map<std::string, std::string> sites;
    std::regex site_global(R"(^(@yugo\.trap_site[\w.]*) = [^\n]*ptr (@[\w.]+) \})");
    std::istringstream lines(ir);
    std::string line;
    std::vector<std::string> all;
    while (std::getline(lines, line)) {
        std::smatch match;
        // LLVM constants can contain megabytes of bytes. libstdc++'s regex engine
        // recursively matches each byte, exhausting the stack on those lines.
        if (line.starts_with('@')) {
            auto name_end = line.find(" = ");
            auto begin = line.find("c\"");
            auto end = line.rfind("\\00\"");
            if (name_end != std::string::npos && begin != std::string::npos &&
                end != std::string::npos && begin > name_end && end >= begin + 2) {
                strings[line.substr(0, name_end)] = line.substr(begin + 2, end - begin - 2);
            }
        }
        if (std::regex_search(line, match, site_global)) {
            sites[match[1]] = match[2];
        }
        all.push_back(line);
    }
    auto excluded = [&](const std::string& message) {
        for (auto known : {"invalid enum payload access", "null pointer", "null reference",
                           "invalid atomic memory ordering", "invalid barrier domain",
                           "invalid enum tag", "null function pointer"}) {
            if (message == known) {
                return true;
            }
        }
        return false;
    };
    std::set<std::string> result;
    std::string current;
    std::regex define(R"(^define [^@]*@([\w.$]+)\()");
    // Parameter attributes (`nonnull`, `noundef`) may stand between a type and its value.
    std::regex runtime_trap(
        R"(call void @_yugo_rt_trap\(ptr [^,]+, i32 [^,]+, i32 [^,]+, ptr [^@,]*(@[\w.]+)\))");
    std::regex environment_trap(R"(call void @yugo_env_trap\(ptr [^@,]*(@yugo\.trap_site[\w.]*))");
    for (const auto& text : all) {
        std::smatch match;
        if (std::regex_search(text, match, define)) {
            current = match[1];
            continue;
        }
        if (text == "}") {
            current.clear();
            continue;
        }
        if (current.empty()) {
            continue;
        }
        std::string message;
        if (std::regex_search(text, match, runtime_trap)) {
            message = strings[match[1]];
        } else if (std::regex_search(text, match, environment_trap)) {
            message = strings[sites[match[1]]];
        } else {
            continue;
        }
        if (!excluded(message)) {
            result.insert(current);
        }
    }
    return result;
}
void check_targets(const Compilation& c, std::string_view name) {
    const auto& module = c.module;
    mir::CallTargets targets(module);
    auto has = [](const std::vector<mir::FunctionId>* candidates, mir::FunctionId function) {
        return !candidates ||
               std::find(candidates->begin(), candidates->end(), function) != candidates->end();
    };
    for (const auto& function : module.functions) {
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                if (in.op == mir::Op::FunctionAddress) {
                    mir::Instruction call;
                    call.op = mir::Op::IndirectCall;
                    call.operands = {in.result};
                    CAPTURE(name, function.name, module.functions[in.callee.value].name);
                    CHECK(has(targets.of(function, call), in.callee));
                } else if ((in.op == mir::Op::DynamicErase || in.op == mir::Op::DynamicBorrow) &&
                           in.witness) {
                    const auto& witness = module.witnesses[in.witness.value];
                    for (uint32_t e = 1; e < module.functions.size(); ++e) {
                        const auto& entry = module.functions[e];
                        auto slot = entry.dynamic_slot.value;
                        if (entry.dynamic_interface != witness.interface ||
                            slot >= witness.methods.size() || !witness.methods[slot]) {
                            continue;
                        }
                        mir::Instruction call;
                        call.op = mir::Op::DynamicCall;
                        call.callee = mir::FunctionId{e};
                        call.operands = {in.result};
                        CAPTURE(name, function.name, entry.name);
                        CHECK(has(targets.of(function, call), witness.methods[slot]));
                    }
                }
            }
        }
    }
}
size_t check_soundness(Compilation& c, std::string_view name) {
    check_targets(c, name);
    std::vector<bool> standard(c.sources.size() + 1, false);
    for (const auto& module : c.source_modules) {
        bool library = module.builtin || standard_module_name(module.name);
        for (auto file : module.files) {
            standard[file.value] = library;
        }
    }
    auto traps = mir::may_trap(c.module, standard);
    auto ir = emit_llvm(c.module, c.sources, c.diagnostics, {OutputKind::LLVM, 2, true});
    REQUIRE(ir.success);
    auto trapping = trapping_functions(ir.bytes);
    size_t agreed = 0;
    for (uint32_t f = 1; f < c.module.functions.size(); ++f) {
        const auto& function = c.module.functions[f];
        if (function.external || !trapping.contains(function.symbol)) {
            continue;
        }
        if (traps[f]) {
            ++agreed;
            continue;
        }
        CAPTURE(name, function.name, function.symbol);
        FAIL_CHECK("a function the predicate calls trap-free traps");
    }
    return agreed;
}
}

TEST_CASE("the predicate agrees with the traps the backend emits", "[no-trap][native]") {
    auto examples = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples";
    size_t checked = 0, agreed = 0;
    for (const auto& entry : std::filesystem::directory_iterator(examples)) {
        if (entry.path().extension() != ".yugo") {
            continue;
        }
        std::string error;
        auto text = read_file(entry.path(), error);
        REQUIRE(text);
        CompileOptions options;
        options.load_module = collection_test::library;
        auto c = compile_for_host({{entry.path().string(), *text}}, options);
        if (!c->ok()) {
            continue;
        }
        agreed += check_soundness(*c, entry.path().filename().string());
        ++checked;
    }
    CHECK(checked > 30);
    CHECK(agreed > 80);
    auto fixtures =
        std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "tests/fixtures/baremetal";
    std::vector<SourceInput> inputs;
    for (auto file : {"kotor.yugo", "start.yugo"}) {
        std::string error;
        auto text = read_file(fixtures / file, error);
        REQUIRE(text);
        inputs.push_back({(fixtures / file).string(), *text});
    }
    CompileOptions options;
    options.load_module = collection_test::library;
    options.target.triple = "arm64-none";
    auto image = compile(std::move(inputs), options);
    INFO(image->diagnostics.render_text(image->sources));
    REQUIRE(image->ok());
    CHECK(check_soundness(*image, "kotor.yugo") > 0);
}
#endif
