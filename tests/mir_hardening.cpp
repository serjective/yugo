#include "collection_support.h"
#include "hosted_compile.h"
#include "yugo/cfg/availability.h"
#include "yugo/frontend.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
namespace {
std::unique_ptr<Compilation> program(std::string source) {
    auto c = compile_for_host({{"mir-contract.yugo", std::move(source)}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    return c;
}
void rejected(const mir::Module& module, std::string_view reason) {
    Diagnostics diagnostics;
    bool valid = true;
    REQUIRE_NOTHROW(valid = mir::verify(module, diagnostics));
    REQUIRE_FALSE(valid);
    REQUIRE(!diagnostics.all().empty());
    CHECK(diagnostics.all()[0].code == "E0901");
    INFO(diagnostics.all()[0].message);
    CHECK(diagnostics.all()[0].message.find(reason) != std::string::npos);
}
}
TEST_CASE("availability facts do not survive a type graph change",
          "[mir][ownership][hardening][availability-facts]") {
    mir::Module sarajevo;
    auto mostar = sarajevo.types.record("Mostar");
    auto edirne = mir::builtin(mir::Builtin::I64);
    sarajevo.types.record(mostar).fields.push_back({"edirne", edirne, false, {}});
    mir::Function ohrid;
    ohrid.name = "ohrid";
    ohrid.parameters.push_back({"ankara", "_", mostar});
    ohrid.locals.push_back({"ankara", mostar, {}, false, true});
    ohrid.blocks.resize(2);
    ohrid.blocks[1].terminator.kind = mir::TermKind::Return;
    Diagnostics bosna;

    SECTION("a new transitive cleanup obligation is checked on the next run") {
        cfg::AvailabilityChecker skopje(sarajevo, ohrid, bosna);
        REQUIRE(skopje.run());
        auto istanbul = sarajevo.types.owner(mir::OwnerKind::Shared, edirne);
        sarajevo.types.record(mostar).fields[0].type = istanbul;
        REQUIRE_FALSE(skopje.run());
        REQUIRE(bosna.all().size() == 1);
        CHECK(bosna.all()[0].code == "E0901");
        CHECK(bosna.all()[0].message.find("live owner without cleanup") != std::string::npos);
    }
    SECTION("a borrowed return cannot reuse an earlier Copyable answer") {
        ohrid.result = mostar;
        ohrid.parameters[0].convention = mir::Convention::Borrowing;
        ohrid.locals[1].convention = mir::Convention::Borrowing;
        ohrid.blocks[1].terminator.value = mir::LocalId{1};
        cfg::AvailabilityChecker skopje(sarajevo, ohrid, bosna);
        REQUIRE(skopje.run());
        sarajevo.types.record(mostar).noncopyable = true;
        REQUIRE_FALSE(skopje.run());
        REQUIRE(bosna.all().size() == 1);
        CHECK(bosna.all()[0].code == "E0901");
        CHECK(bosna.all()[0].message.find("ownership of a borrowed parameter") !=
              std::string::npos);
    }
}
TEST_CASE("MIR rejects lost and duplicated resource ownership", "[mir][ownership][hardening]") {
    const std::string prefix = "struct R { let n: Int; deinit { print(self.n) } }\n";
    SECTION("duplicate consuming operands") {
        auto c = program(prefix + "func main() { let pair = (R(n: 67), R(n: 7)) }");
        auto& fn = c->module.functions[c->module.main.value];
        bool changed = false;
        for (auto& in : fn.blocks[1].instructions) {
            if (in.op == mir::Op::Construct && in.operands.size() == 2) {
                in.operands[1] = in.operands[0];
                changed = true;
            }
        }
        REQUIRE(changed);
        rejected(c->module, "transferred twice");
    }
    SECTION("missing cleanup on one return path") {
        auto c = program(prefix + "func f(_ condition: Bool) { let r = R(n: 67); "
                                  "if condition { return }; print(7) }");
        bool changed = false;
        for (auto& fn : c->module.functions) {
            for (auto& block : fn.blocks) {
                if (block.terminator.kind != mir::TermKind::Return || changed) {
                    continue;
                }
                auto& instructions = block.instructions;
                for (auto it = instructions.begin(); it != instructions.end(); ++it) {
                    if (it->op == mir::Op::Drop && fn.locals[it->place.base.value].name == "r") {
                        instructions.erase(it);
                        changed = true;
                        break;
                    }
                }
            }
        }
        REQUIRE(changed);
        rejected(c->module, "without cleanup");
    }
    SECTION("overwritten result") {
        auto c = program(prefix + "func main() { let r = R(n: 67) }");
        auto& instructions = c->module.functions[c->module.main.value].blocks[1].instructions;
        bool changed = false;
        for (size_t i = 0; i < instructions.size(); ++i) {
            if (instructions[i].op == mir::Op::Construct) {
                auto duplicate = instructions[i];
                instructions.insert(instructions.begin() + i + 1, std::move(duplicate));
                changed = true;
                break;
            }
        }
        REQUIRE(changed);
        rejected(c->module, "overwrites a live owner");
    }
    SECTION("returning borrowed ownership") {
        auto c = program(prefix + "func inspect(_ r: borrowing R) {}");
        bool changed = false;
        for (auto& fn : c->module.functions) {
            if (fn.parameters.size() != 1 ||
                fn.parameters[0].convention != mir::Convention::Borrowing) {
                continue;
            }
            fn.result = fn.parameters[0].type;
            fn.blocks[1].terminator.value = mir::LocalId{1};
            changed = true;
        }
        REQUIRE(changed);
        rejected(c->module, "borrowed parameter");
    }
    SECTION("self store of an owner") {
        auto c = program(prefix + "func main() { let r = R(n: 67) }");
        auto& main = c->module.functions[c->module.main.value];
        auto& instructions = main.blocks[1].instructions;
        bool changed = false;
        for (size_t i = 0; i < instructions.size(); ++i) {
            auto r = instructions[i].result;
            if (r && main.locals[r.value].name == "r") {
                auto self = instructions[i];
                self.op = mir::Op::Store;
                self.result = {};
                self.place = mir::Place{r, {}};
                self.operands = {r};
                instructions.insert(instructions.begin() + i + 1, std::move(self));
                changed = true;
                break;
            }
        }
        REQUIRE(changed);
        rejected(c->module, "own destination");
    }
}
TEST_CASE("MIR metadata cannot bypass structural validation", "[mir][robustness][hardening]") {
    auto c = program("func main() -> Int { var n = 67; if n > 0 { n -= 1 }; return n }");
    SECTION("unused invalid place") {
        auto& in = c->module.functions[c->module.main.value].blocks[1].instructions[0];
        in.place.projections.push_back({mir::ProjectionKind::Index, 0, mir::LocalId{UINT32_MAX}});
        rejected(c->module, "unexpected place");
    }
    SECTION("unused invalid terminator value") {
        auto& fn = c->module.functions[c->module.main.value];
        bool changed = false;
        for (auto& block : fn.blocks) {
            if (block.terminator.kind == mir::TermKind::Jump) {
                block.terminator.value = mir::LocalId{UINT32_MAX};
                changed = true;
            }
        }
        REQUIRE(changed);
        rejected(c->module, "unexpected terminator");
    }
    SECTION("noncanonical builtin representation") {
        c->module.types[mir::builtin(mir::Builtin::Bool)] =
            c->module.types[mir::builtin(mir::Builtin::I64)];
        rejected(c->module, "builtin type");
    }
    SECTION("noncanonical 16-bit float precision") {
        std::get<mir::ScalarType>(c->module.types[mir::builtin(mir::Builtin::BF16)].data)
            .precision = 11;
        rejected(c->module, "builtin type");
    }
    SECTION("invalid entry ABI") {
        c->module.functions[c->module.main.value].parameters.push_back(
            {"unexpected", "", mir::builtin(mir::Builtin::I64), mir::Convention::Owned});
        rejected(c->module, "entry function");
    }
    SECTION("invalid numeric operation") {
        auto& fn = c->module.functions[c->module.main.value];
        bool changed = false;
        for (auto& block : fn.blocks) {
            for (auto& in : block.instructions) {
                if (in.op == mir::Op::Binary) {
                    in.binary = static_cast<mir::Binary>(255);
                    changed = true;
                }
            }
        }
        REQUIRE(changed);
        rejected(c->module, "unknown binary");
    }
    SECTION("stored scoped view") {
        auto type = c->module.types.record("Bad");
        auto view = c->module.types.pointer(mir::builtin(mir::Builtin::I64), false, true);
        c->module.types.record(type).fields.push_back({"view", view, false, {}});
        rejected(c->module, "explicitly scoped record");
    }
}
TEST_CASE("MIR cannot manufacture mutable access through a shared view",
          "[mir][borrowing][hardening]") {
    auto c = program("func f(_ value: inout Int) { let r = inout value; r.pointee = 67 }");
    bool changed = false;
    for (uint32_t i = 1; i < c->module.types.size(); ++i) {
        auto type = mir::TypeId{i};
        if (c->module.types[type].kind == mir::TypeKind::Reference) {
            std::get<mir::PointerType>(c->module.types[type].data).writable = false;
            changed = true;
        }
    }
    REQUIRE(changed);
    rejected(c->module, "read-only storage");
}
TEST_CASE("MIR rejects malformed atomic and cell contracts", "[mir][hardening][atomics]") {
    const std::string source = R"(
import builtin
func main() -> Int {
    let bursa = builtin.raw_atomic<Int>(60)
    let flag = builtin.raw_atomic<Bool>(false)
    let previous = builtin.raw_atomic_exchange<Bool>(flag, true, 0)
    let word = builtin.raw_atomic<u32>(0)
    let expired = builtin.raw_atomic_wait(word, 1, 0)
    return builtin.raw_atomic_load<Int>(bursa, 2) + 7
}
)";
    auto find = [](mir::Function& fn, cfg::RawOp op) -> mir::Instruction& {
        for (auto& block : fn.blocks) {
            for (auto& in : block.instructions) {
                if (in.op == mir::Op::Raw && in.raw == op) {
                    return in;
                }
            }
        }
        FAIL("missing raw operation");
        throw std::logic_error("unreachable");
    };
    SECTION("element type differs from the cell") {
        auto c = program(source);
        auto& fn = c->module.functions[c->module.main.value];
        find(fn, cfg::RawOp::AtomicLoad).element_type.value = mir::builtin(mir::Builtin::U64).value;
        rejected(c->module, "raw operation differs");
    }
    SECTION("ordering operand has the wrong width") {
        auto c = program(source);
        auto& fn = c->module.functions[c->module.main.value];
        auto ordering = find(fn, cfg::RawOp::AtomicLoad).operands[1];
        fn.locals[ordering.value].type = mir::builtin(mir::Builtin::U64);
        rejected(c->module, "");
    }
    SECTION("wait requires a u32 cell") {
        auto c = program(source);
        auto& fn = c->module.functions[c->module.main.value];
        auto integer_cell = find(fn, cfg::RawOp::AtomicLoad).operands[0];
        find(fn, cfg::RawOp::AtomicWait).operands[0] = integer_cell;
        rejected(c->module, "raw operation differs");
    }
    SECTION("integer read-modify-write requires an integer") {
        auto c = program(source);
        auto& fn = c->module.functions[c->module.main.value];
        find(fn, cfg::RawOp::AtomicExchange).raw = cfg::RawOp::AtomicFetchAdd;
        rejected(c->module, "raw operation differs");
    }
    SECTION("atomic cells hold atomic values") {
        auto c = program(source);
        c->module.types.cell(mir::builtin(mir::Builtin::F64), true);
        rejected(c->module, "type metadata");
    }
    SECTION("cells cannot hold scoped views") {
        auto c = program(source);
        auto view = c->module.types.pointer(mir::builtin(mir::Builtin::I64), false, true);
        c->module.types.cell(view, false);
        rejected(c->module, "cells require an owned");
    }
}
TEST_CASE("MIR rejects malformed byte operations", "[mir][hardening][bytes]") {
    const std::string source = R"(
import builtin
func main() -> Int {
    let bitola = [u8(6), 7]
    let wide = [u16(6), 7]
    let wide_view = builtin.read_span(wide)
    if builtin.bytes_equal(builtin.read_span(bitola), builtin.read_span(bitola)) {
        return builtin.find_byte(builtin.read_span(bitola), 0, 7) + wide_view.count
    }
    return 0
}
)";
    auto find = [](mir::Function& fn, cfg::RawOp op) -> mir::Instruction& {
        for (auto& block : fn.blocks) {
            for (auto& in : block.instructions) {
                if (in.op == mir::Op::Raw && in.raw == op) {
                    return in;
                }
            }
        }
        FAIL("missing raw operation");
        throw std::logic_error("unreachable");
    };
    SECTION("byte operations take no element type") {
        auto c = program(source);
        auto& fn = c->module.functions[c->module.main.value];
        find(fn, cfg::RawOp::BytesEqual).element_type.value = mir::builtin(mir::Builtin::U8).value;
        rejected(c->module, "raw operation differs");
    }
    SECTION("operands are spans of bytes") {
        auto c = program(source);
        auto& fn = c->module.functions[c->module.main.value];
        mir::LocalId wide;
        for (uint32_t i = 0; i < fn.locals.size(); ++i) {
            auto type = fn.locals[i].type;
            if (c->module.types[type].kind == mir::TypeKind::Span &&
                c->module.types.span(type).element == mir::builtin(mir::Builtin::U16)) {
                wide = mir::LocalId{i};
            }
        }
        REQUIRE(wide);
        find(fn, cfg::RawOp::BytesEqual).operands[1] = wide;
        rejected(c->module, "raw operation differs");
    }
    SECTION("a search's needle is a byte") {
        auto c = program(source);
        auto& fn = c->module.functions[c->module.main.value];
        auto& search = find(fn, cfg::RawOp::FindByte);
        search.operands[2] = search.operands[1];
        rejected(c->module, "raw operation differs");
    }
}
TEST_CASE("MIR rejects malformed columns view contracts", "[mir][hardening][columns]") {
    const std::string source = R"(
import core
struct Spark: core.Columnar {
    var x: f64
    var vx: f64
}
func main() -> Int {
    var bitola = core.columns<Spark>(capacity: 2)
    bitola.append(Spark(x: 6.0, vx: 7.0))
    let view = bitola.mutable_columns()
    view.x[0] = view.vx[0]
    return Int(bitola[0].x) + 60
}
)";
    auto with_core = [&]() {
        CompileOptions options;
        options.load_module = collection_test::library;
        auto c = compile_for_host({{"mir-contract.yugo", source}}, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        return c;
    };
    auto anchor = [](mir::Module& module) -> mir::Instruction& {
        for (auto& fn : module.functions) {
            for (auto& block : fn.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == mir::Op::Raw && in.raw == cfg::RawOp::Anchor) {
                        return in;
                    }
                }
            }
        }
        FAIL("missing raw_anchor");
        throw std::logic_error("unreachable");
    };
    SECTION("the anchored value keeps its type") {
        auto c = with_core();
        anchor(c->module).element_type.value = mir::builtin(mir::Builtin::I64).value;
        rejected(c->module, "raw operation differs");
    }
    SECTION("the anchor is a mutable reference") {
        auto c = with_core();
        auto& in = anchor(c->module);
        in.operands[1] = in.operands[0];
        rejected(c->module, "raw operation differs");
    }
    SECTION("only span records are views") {
        auto c = with_core();
        auto spark = c->module.types.named("Main.Spark");
        REQUIRE(c->module.types.valid(spark));
        c->module.types.record(spark).column_view = 2;
        rejected(c->module, "invalid columns view contract");
    }
}
TEST_CASE("MIR rejects malformed scoped thread contracts", "[mir][hardening][threads]") {
    auto c = [] {
        CompileOptions options;
        options.load_module = [](std::string_view name) -> ModuleLoadResult {
            return name == "core" ? collection_test::library(name) : ModuleLoadResult{};
        };
        return compile_for_host({{"mir-scoped.yugo", R"(
import core
func main() -> Int {
    var bursa = 60
    let t = core.scoped_spawn({ [v = inout bursa] consuming () -> Int in
        v.pointee += 7
        return 0 })
    return core.join_scoped(consume t) + bursa
}
)"}},
                                options);
    };
    auto find = [](mir::Module& module, mir::Op op) -> mir::Instruction& {
        for (auto& fn : module.functions) {
            for (auto& block : fn.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == op) {
                        return in;
                    }
                }
            }
        }
        FAIL("missing operation");
        throw std::logic_error("unreachable");
    };
    SECTION("a scoped spawn cannot acquire a stack argument") {
        auto compilation = c();
        REQUIRE(compilation->ok());
        auto& module = compilation->module;
        auto& spawn = find(module, mir::Op::ThreadSpawn);
        spawn.operands.push_back(spawn.operands.front());
        rejected(module, "only an owned thread accepts a stack size");
    }
    SECTION("an owned thread cannot carry scoped input") {
        auto compilation = c();
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        auto& module = compilation->module;
        auto& spawn = find(module, mir::Op::ThreadSpawn);
        mir::TypeId spawned;
        for (auto& fn : module.functions) {
            for (auto& block : fn.blocks) {
                for (auto& in : block.instructions) {
                    if (&in == &spawn) {
                        spawned = fn.locals[spawn.result.value].type;
                    }
                }
            }
        }
        // Copies: creating types below may move the type table.
        auto variants = module.types.enumeration(spawned).variants;
        auto payload = module.types.record(variants[0].payload).fields[0].type;
        auto input = module.types.record(variants[1].payload).fields[0].type;
        auto owned = module.types.result(
            module.types.owner(mir::OwnerKind::Thread, module.types.guard(payload).element), input);
        for (auto& fn : module.functions) {
            for (auto& local : fn.locals) {
                if (local.type == spawned) {
                    local.type = owned;
                }
            }
        }
        rejected(module, "");
    }
    SECTION("scoped handles have no payload projection") {
        auto compilation = c();
        REQUIRE(compilation->ok());
        auto& module = compilation->module;
        auto& join = find(module, mir::Op::ThreadJoin);
        auto handle = join.operands[0];
        auto& fn = [&]() -> mir::Function& {
            for (auto& fn : module.functions) {
                for (auto& block : fn.blocks) {
                    for (auto& in : block.instructions) {
                        if (&in == &join) {
                            return fn;
                        }
                    }
                }
            }
            throw std::logic_error("unreachable");
        }();
        mir::Instruction load;
        load.op = mir::Op::Load;
        load.place.base = handle;
        load.place.projections.push_back({mir::ProjectionKind::GuardPayload, 0, {}});
        load.result = join.result;
        auto& block = fn.blocks[1];
        block.instructions.insert(block.instructions.begin(), load);
        rejected(module, "");
    }
}

TEST_CASE("MIR rejects malformed coroutine contracts", "[mir][hardening][async]") {
    auto c = [] {
        CompileOptions options;
        options.load_module = [](std::string_view name) -> ModuleLoadResult {
            ModuleLoadResult result;
            if (name != "core") {
                result.error = "unknown standard module";
                return result;
            }
            auto root = std::filesystem::path(YUGO_TEST_STDLIB) / "core";
            std::vector<std::filesystem::path> paths;
            for (const auto& entry : std::filesystem::directory_iterator(root)) {
                if (entry.path().extension() == ".yugo") {
                    paths.push_back(entry.path());
                }
            }
            std::sort(paths.begin(), paths.end());
            for (const auto& path : paths) {
                auto text = read_file(path, result.error);
                if (text) {
                    result.files.push_back({path.string(), *text});
                }
            }
            return result;
        };
        return compile_for_host({{"mir-coroutine.yugo", R"(
import core
struct Once: core.Future {
    public typealias Output = ()
    var done: Bool
    public unsafe mutating func poll(_ context: borrowing core.Context) -> core.Poll<()> {
        if self.done {
            return .ready(())
        }
        self.done = true
        return .pending
    }
}
async func izmit(_ base: Int) -> Int {
    let kept = base + 60
    await Once(done: false)
    return kept + 7
}
func main() -> Int {
    let future = izmit(0)
    drop(future)
    return 67
}
)"}},
                                options);
    };
    auto body = [](mir::Module& module) -> mir::Function& {
        for (auto& fn : module.functions) {
            if (fn.coroutine) {
                return fn;
            }
        }
        FAIL("missing coroutine");
        throw std::logic_error("unreachable");
    };
    auto suspension = [](mir::Function& fn) -> mir::Terminator& {
        for (size_t b = 2; b < fn.blocks.size(); ++b) {
            if (fn.blocks[b].terminator.kind == mir::TermKind::Suspend) {
                return fn.blocks[b].terminator;
            }
        }
        FAIL("missing suspension");
        throw std::logic_error("unreachable");
    };
    SECTION("the original program verifies") {
        auto compilation = c();
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        Diagnostics diagnostics;
        CHECK(mir::verify(compilation->module, diagnostics));
    }
    SECTION("a coroutine enters through an empty suspension") {
        auto compilation = c();
        REQUIRE(compilation->ok());
        auto& fn = body(compilation->module);
        fn.blocks[1].terminator.kind = mir::TermKind::Jump;
        fn.blocks[1].terminator.second = {};
        rejected(compilation->module, "empty suspension");
    }
    SECTION("resumption never reaches cancellation") {
        auto compilation = c();
        REQUIRE(compilation->ok());
        auto& fn = body(compilation->module);
        auto& term = suspension(fn);
        std::swap(term.first, term.second);
        rejected(compilation->module, "");
    }
    SECTION("only async bodies suspend") {
        auto compilation = c();
        REQUIRE(compilation->ok());
        auto& module = compilation->module;
        auto& main = module.functions[module.main.value];
        main.blocks[1].terminator = {
            mir::TermKind::Suspend, {}, {}, mir::BlockId{1}, mir::BlockId{1}};
        rejected(module, "only async bodies suspend or cancel");
    }
    SECTION("a local live across a suspension must be frame-resident") {
        auto compilation = c();
        REQUIRE(compilation->ok());
        auto& module = compilation->module;
        auto& fn = body(module);
        auto& frame = module.types.coroutine(fn.coroutine->frame);
        REQUIRE(fn.coroutine->resident.size() >= 2);
        auto dropped = fn.coroutine->resident.back();
        fn.coroutine->resident.pop_back();
        frame.slots.pop_back();
        frame.flags.pop_back();
        auto held =
            std::find(frame.resident.begin(), frame.resident.end(), fn.locals[dropped.value].type);
        if (held != frame.resident.end() && !fn.locals[dropped.value].parameter) {
            frame.resident.erase(held);
        }
        rejected(module, "not frame-resident");
    }
    SECTION("residents holding values together cannot share bytes") {
        auto compilation = c();
        REQUIRE(compilation->ok());
        auto& module = compilation->module;
        auto& fn = body(module);
        auto& frame = module.types.coroutine(fn.coroutine->frame);
        REQUIRE(fn.coroutine->resident.size() >= 2);
        frame.slots[2] = frame.slots[1];
        rejected(module, "");
    }
    SECTION("slots lie inside the frame") {
        auto compilation = c();
        REQUIRE(compilation->ok());
        auto& module = compilation->module;
        auto& fn = body(module);
        auto& frame = module.types.coroutine(fn.coroutine->frame);
        frame.slots.back() = frame.size;
        rejected(module, "outside its frame");
    }
    SECTION("polls resume whole frame locals with the current context") {
        auto compilation = c();
        REQUIRE(compilation->ok());
        auto& module = compilation->module;
        for (auto& fn : module.functions) {
            for (auto& block : fn.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == mir::Op::CoroutinePoll) {
                        in.place.base = in.operands[0];
                    }
                }
            }
        }
        rejected(module, "a poll resumes a frame stored in a whole local");
    }
    SECTION("the context exists only in async bodies") {
        auto compilation = c();
        REQUIRE(compilation->ok());
        auto& module = compilation->module;
        auto& main = module.functions[module.main.value];
        mir::Instruction context;
        context.op = mir::Op::CoroutineContext;
        context.result = mir::LocalId{static_cast<uint32_t>(main.locals.size())};
        main.locals.push_back({"", module.coroutine_context, {}, false});
        main.blocks[1].instructions.insert(main.blocks[1].instructions.begin(), context);
        rejected(module, "a coroutine context exists only in async bodies");
    }
    SECTION("async functions cannot form function pointers") {
        auto compilation = c();
        REQUIRE(compilation->ok());
        auto& module = compilation->module;
        auto& main = module.functions[module.main.value];
        for (auto& block : main.blocks) {
            for (auto& in : block.instructions) {
                if (in.op == mir::Op::Call && module.functions[in.callee.value].coroutine) {
                    auto& fn = module.functions[in.callee.value];
                    mir::FunctionType signature;
                    signature.result = fn.result;
                    for (const auto& parameter : fn.parameters) {
                        signature.parameters.push_back(parameter.type);
                    }
                    in.op = mir::Op::FunctionAddress;
                    in.operands.clear();
                    main.locals[in.result.value].type = module.types.function(std::move(signature));
                }
            }
        }
        rejected(module, "");
    }
}
TEST_CASE("MIR rejects malformed in-place tag reads", "[mir][hardening][patterns]") {
    const std::string source = "struct Kapija { let id: Int; deinit { print(self.id) } }\n"
                               "enum Door { case open(Kapija); case shut }\n"
                               "func index(_ door: borrowing Door) -> Int { "
                               "return #case_index(of: door) }\n"
                               "func main() -> Int { let d = Door.shut; return 67 + index(d) - 1 }";
    auto locate = [](mir::Module& module) -> std::pair<mir::Function*, mir::Instruction*> {
        for (auto& fn : module.functions) {
            for (auto& block : fn.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == mir::Op::PlaceTag) {
                        return {&fn, &in};
                    }
                }
            }
        }
        return {nullptr, nullptr};
    };
    SECTION("the well-formed program verifies") {
        auto c = program(source);
        REQUIRE(locate(c->module).second);
        Diagnostics diagnostics;
        CHECK(mir::verify(c->module, diagnostics));
    }
    SECTION("value operands are not accepted") {
        auto c = program(source);
        auto [fn, in] = locate(c->module);
        REQUIRE(in);
        in->operands.push_back(in->result);
        rejected(c->module, "operand");
    }
    SECTION("the place must hold an enum") {
        auto c = program(source);
        auto [fn, in] = locate(c->module);
        REQUIRE(in);
        in->place.projections.push_back({mir::ProjectionKind::Payload, 0, {}});
        rejected(c->module, "enum place");
    }
    SECTION("the result is U32") {
        auto c = program(source);
        auto [fn, in] = locate(c->module);
        REQUIRE(in);
        fn->locals[in->result.value].type = mir::builtin(mir::Builtin::I64);
        rejected(c->module, "");
    }
}
TEST_CASE("MIR rejects malformed generator contracts", "[mir][hardening][generators]") {
    auto c = [] {
        CompileOptions options;
        options.load_module = [](std::string_view name) -> ModuleLoadResult {
            ModuleLoadResult result;
            if (name != "core") {
                result.error = "unknown standard module";
                return result;
            }
            auto root = std::filesystem::path(YUGO_TEST_STDLIB) / "core";
            std::vector<std::filesystem::path> paths;
            for (const auto& entry : std::filesystem::directory_iterator(root)) {
                if (entry.path().extension() == ".yugo") {
                    paths.push_back(entry.path());
                }
            }
            std::sort(paths.begin(), paths.end());
            for (const auto& path : paths) {
                auto text = read_file(path, result.error);
                if (text) {
                    result.files.push_back({path.string(), *text});
                }
            }
            return result;
        };
        auto compilation = compile_for_host({{"mir-generator.yugo", R"(
import core
func edirne(_ base: Int) -> yields Int {
    yield base + 60
    yield 7
}
func main() -> Int {
    var total = 0
    for value in consume edirne(0) { total += value }
    return total
}
)"}},
                                            options);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        return compilation;
    };
    auto body = [](mir::Module& module) -> mir::Function& {
        for (auto& fn : module.functions) {
            if (fn.coroutine) {
                return fn;
            }
        }
        FAIL("missing generator");
        throw std::logic_error("unreachable");
    };
    auto yielding = [](mir::Function& fn) -> mir::Block& {
        for (size_t b = 2; b < fn.blocks.size(); ++b) {
            if (fn.blocks[b].terminator.kind == mir::TermKind::Suspend) {
                return fn.blocks[b];
            }
        }
        FAIL("missing suspension");
        throw std::logic_error("unreachable");
    };
    SECTION("the original program verifies") {
        auto compilation = c();
        auto& fn = body(compilation->module);
        CHECK(fn.coroutine->kind == cfg::CoroutineKind::Generator);
        CHECK(yielding(fn).instructions.back().op == mir::Op::CoroutineYield);
        Diagnostics diagnostics;
        CHECK(mir::verify(compilation->module, diagnostics));
    }
    SECTION("a generator suspends only after a yield") {
        auto compilation = c();
        yielding(body(compilation->module)).instructions.pop_back();
        rejected(compilation->module, "only after a yield");
    }
    SECTION("a yield ends its suspending block") {
        auto compilation = c();
        auto& block = yielding(body(compilation->module));
        auto produce = block.instructions.back();
        block.instructions.insert(block.instructions.end() - 1, produce);
        rejected(compilation->module, "must end a suspending block");
    }
    SECTION("a yield produces the element type") {
        auto compilation = c();
        auto& fn = body(compilation->module);
        auto& produce = yielding(fn).instructions.back();
        auto wrong = static_cast<uint32_t>(fn.locals.size());
        fn.locals.push_back({"", mir::builtin(mir::Builtin::Bool), {}, true});
        produce.operands = {mir::LocalId{wrong}};
        rejected(compilation->module, "");
    }
    SECTION("only generator bodies yield") {
        auto compilation = c();
        auto& module = compilation->module;
        auto& main = module.functions[module.main.value];
        mir::Instruction produce;
        produce.op = mir::Op::CoroutineYield;
        produce.operands = {mir::LocalId{1}};
        main.blocks[1].instructions.insert(main.blocks[1].instructions.begin(), produce);
        rejected(module, "yield exists only in generator bodies");
    }
    SECTION("generators have no context") {
        auto compilation = c();
        auto& fn = body(compilation->module);
        fn.coroutine->kind = cfg::CoroutineKind::Future;
        rejected(compilation->module, "");
    }
    SECTION("resuming a generator takes no context") {
        auto compilation = c();
        auto& module = compilation->module;
        for (auto& fn : module.functions) {
            for (auto& block : fn.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == mir::Op::CoroutinePoll) {
                        in.operands.push_back(in.result);
                        rejected(module, "");
                        return;
                    }
                }
            }
        }
        FAIL("missing resume");
    }
}
TEST_CASE("MIR rejects malformed Yield<T> coroutine contracts", "[mir][hardening][generators]") {
    auto c = [] {
        CompileOptions options;
        options.load_module = [](std::string_view name) -> ModuleLoadResult {
            ModuleLoadResult result;
            if (name != "core") {
                result.error = "unknown standard module";
                return result;
            }
            auto root = std::filesystem::path(YUGO_TEST_STDLIB) / "core";
            std::vector<std::filesystem::path> paths;
            for (const auto& entry : std::filesystem::directory_iterator(root)) {
                if (entry.path().extension() == ".yugo") {
                    paths.push_back(entry.path());
                }
            }
            std::sort(paths.begin(), paths.end());
            for (const auto& path : paths) {
                auto text = read_file(path, result.error);
                if (text) {
                    result.files.push_back({path.string(), *text});
                }
            }
            return result;
        };
        auto compilation = compile_for_host({{"mir-yielding.yugo", R"(
import core
func bursa(_ base: Int) -> Int uses Yield<Int> {
    yield base + 60
    return 7
}
func edirne() -> yields Int {
    let last = await bursa(0)
    yield last
}
func main() -> Int {
    var total = 0
    for value in consume edirne() { total += value }
    return total
}
)"}},
                                            options);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        return compilation;
    };
    auto helper = [](mir::Module& module) -> mir::Function& {
        for (auto& fn : module.functions) {
            if (fn.coroutine && fn.coroutine->kind == cfg::CoroutineKind::Yielding) {
                return fn;
            }
        }
        FAIL("missing Yield<T> function");
        throw std::logic_error("unreachable");
    };
    auto yielding = [](mir::Function& fn) -> mir::Block& {
        for (size_t b = 2; b < fn.blocks.size(); ++b) {
            if (fn.blocks[b].terminator.kind == mir::TermKind::Suspend) {
                return fn.blocks[b];
            }
        }
        FAIL("missing suspension");
        throw std::logic_error("unreachable");
    };
    SECTION("the original program verifies") {
        auto compilation = c();
        auto& fn = helper(compilation->module);
        CHECK(!fn.coroutine->context);
        CHECK(yielding(fn).instructions.back().op == mir::Op::CoroutineYield);
        Diagnostics diagnostics;
        CHECK(mir::verify(compilation->module, diagnostics));
    }
    SECTION("a Yield<T> function suspends only after a yield") {
        auto compilation = c();
        yielding(helper(compilation->module)).instructions.pop_back();
        rejected(compilation->module, "only after a yield");
    }
    SECTION("its step value is not a generator's Optional") {
        auto compilation = c();
        auto& fn = helper(compilation->module);
        fn.coroutine->kind = cfg::CoroutineKind::Generator;
        rejected(compilation->module, "");
    }
    SECTION("it has no context") {
        auto compilation = c();
        auto& fn = helper(compilation->module);
        mir::Instruction context;
        context.op = mir::Op::CoroutineContext;
        context.result = mir::LocalId{1};
        fn.blocks[2].instructions.insert(fn.blocks[2].instructions.begin(), context);
        rejected(compilation->module, "a coroutine context exists only in async bodies");
    }
    SECTION("resuming it takes no context") {
        auto compilation = c();
        auto& module = compilation->module;
        for (auto& fn : module.functions) {
            if (!fn.coroutine || fn.coroutine->kind != cfg::CoroutineKind::Generator) {
                continue;
            }
            for (auto& block : fn.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == mir::Op::CoroutinePoll) {
                        in.operands.push_back(in.result);
                        rejected(module, "");
                        return;
                    }
                }
            }
        }
        FAIL("missing resume");
    }
}
TEST_CASE("MIR rejects malformed suspending-effect coroutine contracts",
          "[mir][hardening][effects]") {
    auto c = [] {
        CompileOptions options;
        options.load_module = [](std::string_view name) -> ModuleLoadResult {
            ModuleLoadResult result;
            if (name != "core") {
                result.error = "unknown standard module";
                return result;
            }
            auto root = std::filesystem::path(YUGO_TEST_STDLIB) / "core";
            std::vector<std::filesystem::path> paths;
            for (const auto& entry : std::filesystem::directory_iterator(root)) {
                if (entry.path().extension() == ".yugo") {
                    paths.push_back(entry.path());
                }
            }
            std::sort(paths.begin(), paths.end());
            for (const auto& path : paths) {
                auto text = read_file(path, result.error);
                if (text) {
                    result.files.push_back({path.string(), *text});
                }
            }
            return result;
        };
        auto compilation = compile_for_host({{"mir-requesting.yugo", R"(
import core
effect Girdi {
    suspend func more() -> Int
}
func iki() -> Int uses Girdi {
    let a = await Girdi.more()
    return a + 7
}
struct Sabit: Girdi {
    func more() -> Int { return 60 }
}
func main() -> Int {
    provide Girdi = Sabit() {
        return await iki()
    }
}
)"}},
                                            options);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        return compilation;
    };
    auto requesting = [](mir::Module& module) -> mir::Function& {
        for (auto& fn : module.functions) {
            if (fn.coroutine && fn.coroutine->kind == cfg::CoroutineKind::Requesting) {
                return fn;
            }
        }
        FAIL("missing suspending function");
        throw std::logic_error("unreachable");
    };
    auto first = [](mir::Module& module, mir::Op op) -> mir::Instruction& {
        for (auto& fn : module.functions) {
            for (auto& block : fn.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == op) {
                        return in;
                    }
                }
            }
        }
        FAIL("missing instruction");
        throw std::logic_error("unreachable");
    };
    SECTION("the original program verifies") {
        auto compilation = c();
        auto& fn = requesting(compilation->module);
        CHECK(fn.coroutine->context);
        Diagnostics diagnostics;
        CHECK(mir::verify(compilation->module, diagnostics));
    }
    SECTION("only suspending functions read a resume input") {
        auto compilation = c();
        auto& module = compilation->module;
        auto& main = module.functions[module.main.value];
        auto input = first(module, mir::Op::CoroutineInput);
        main.blocks[1].instructions.insert(main.blocks[1].instructions.begin(), input);
        rejected(module, "a resume input exists only in bodies of suspending functions");
    }
    SECTION("resuming one takes its owned input") {
        auto compilation = c();
        first(compilation->module, mir::Op::CoroutinePoll).operands.clear();
        rejected(compilation->module, "");
    }
    SECTION("its input is not a Yield<T> function's") {
        auto compilation = c();
        requesting(compilation->module).coroutine->kind = cfg::CoroutineKind::Yielding;
        rejected(compilation->module, "");
    }
    SECTION("it suspends only after a request") {
        auto compilation = c();
        auto& fn = requesting(compilation->module);
        for (size_t b = 2; b < fn.blocks.size(); ++b) {
            if (fn.blocks[b].terminator.kind == mir::TermKind::Suspend) {
                fn.blocks[b].instructions.pop_back();
                break;
            }
        }
        rejected(compilation->module, "only after a request");
    }
}
TEST_CASE("MIR rejects malformed mixed async frames", "[mir][hardening][effects]") {
    auto c = [] {
        CompileOptions options;
        options.load_module = [](std::string_view name) -> ModuleLoadResult {
            ModuleLoadResult result;
            if (name != "core") {
                result.error = "unknown standard module";
                return result;
            }
            auto root = std::filesystem::path(YUGO_TEST_STDLIB) / "core";
            std::vector<std::filesystem::path> paths;
            for (const auto& entry : std::filesystem::directory_iterator(root)) {
                if (entry.path().extension() == ".yugo") {
                    paths.push_back(entry.path());
                }
            }
            std::sort(paths.begin(), paths.end());
            for (const auto& path : paths) {
                auto text = read_file(path, result.error);
                if (text) {
                    result.files.push_back({path.string(), *text});
                }
            }
            return result;
        };
        auto compilation = compile_for_host({{"mir-mixed.yugo", R"(
import core
effect Girdi {
    suspend func more() -> Int
}
async func bir() -> Int { return 1 }
async func iki() -> Int uses Girdi {
    let one = await bir()
    let a = await Girdi.more()
    return a + one + 6
}
struct Sabit: Girdi {
    func more() -> Int { return 60 }
}
async func surucu() -> Int {
    provide Girdi = Sabit() {
        return await iki()
    }
}
func main() -> Int {
    return 67
}
)"}},
                                            options);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        return compilation;
    };
    auto mixed = [](mir::Module& module) -> mir::Function& {
        for (auto& fn : module.functions) {
            if (fn.coroutine && fn.coroutine->kind == cfg::CoroutineKind::AsyncRequesting) {
                return fn;
            }
        }
        FAIL("missing mixed frame");
        throw std::logic_error("unreachable");
    };
    auto request = [](mir::Function& fn) -> mir::Block& {
        for (auto& block : fn.blocks) {
            if (!block.instructions.empty() &&
                block.instructions.back().op == mir::Op::CoroutineRequest) {
                return block;
            }
        }
        FAIL("missing request");
        throw std::logic_error("unreachable");
    };
    SECTION("the original program verifies") {
        auto compilation = c();
        auto& fn = mixed(compilation->module);
        CHECK(request(fn).terminator.kind == mir::TermKind::Suspend);
        Diagnostics diagnostics;
        CHECK(mir::verify(compilation->module, diagnostics));
    }
    SECTION("a request ends its suspending block") {
        auto compilation = c();
        auto& block = request(mixed(compilation->module));
        auto produce = block.instructions.back();
        block.instructions.insert(block.instructions.end() - 1, produce);
        rejected(compilation->module, "a request must end a suspending block");
    }
    SECTION("only requesting kinds request") {
        auto compilation = c();
        auto& module = compilation->module;
        auto produce = request(mixed(module)).instructions.back();
        produce.operands = {mir::LocalId{1}};
        auto& main = module.functions[module.main.value];
        main.blocks[1].instructions.insert(main.blocks[1].instructions.begin(), produce);
        rejected(module, "a request exists only in bodies that request and suspend");
    }
    SECTION("its step value has three cases") {
        auto compilation = c();
        mixed(compilation->module).coroutine->kind = cfg::CoroutineKind::Requesting;
        rejected(compilation->module, "");
    }
}
TEST_CASE("MIR rejects malformed mixed generator frames", "[mir][hardening][effects]") {
    auto c = [] {
        CompileOptions options;
        options.load_module = [](std::string_view name) -> ModuleLoadResult {
            ModuleLoadResult result;
            if (name != "core") {
                result.error = "unknown standard module";
                return result;
            }
            auto root = std::filesystem::path(YUGO_TEST_STDLIB) / "core";
            std::vector<std::filesystem::path> paths;
            for (const auto& entry : std::filesystem::directory_iterator(root)) {
                if (entry.path().extension() == ".yugo") {
                    paths.push_back(entry.path());
                }
            }
            std::sort(paths.begin(), paths.end());
            for (const auto& path : paths) {
                auto text = read_file(path, result.error);
                if (text) {
                    result.files.push_back({path.string(), *text});
                }
            }
            return result;
        };
        auto compilation = compile_for_host({{"mir-mixed-generator.yugo", R"(
import core
effect Girdi {
    suspend func more() -> Int
}
func sayilar() -> yields Int uses Girdi {
    yield await Girdi.more()
    yield 7
}
struct Sabit: Girdi {
    func more() -> Int { return 60 }
}
func main() -> Int {
    var total = 0
    provide Girdi = Sabit() {
        for x in sayilar() {
            total += x
        }
    }
    return total
}
)"}},
                                            options);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        return compilation;
    };
    auto generator = [](mir::Module& module) -> mir::Function& {
        for (auto& fn : module.functions) {
            if (fn.coroutine && fn.coroutine->kind == cfg::CoroutineKind::GeneratorRequesting) {
                return fn;
            }
        }
        FAIL("missing mixed generator frame");
        throw std::logic_error("unreachable");
    };
    auto ending = [](mir::Function& fn, mir::Op op) -> mir::Block& {
        for (auto& block : fn.blocks) {
            if (!block.instructions.empty() && block.instructions.back().op == op) {
                return block;
            }
        }
        FAIL("missing instruction");
        throw std::logic_error("unreachable");
    };
    auto poll = [](mir::Module& module) -> mir::Instruction& {
        for (auto& block : module.functions[module.main.value].blocks) {
            for (auto& in : block.instructions) {
                if (in.op == mir::Op::CoroutinePoll) {
                    return in;
                }
            }
        }
        FAIL("missing poll");
        throw std::logic_error("unreachable");
    };
    SECTION("the original program verifies") {
        auto compilation = c();
        auto& fn = generator(compilation->module);
        CHECK(ending(fn, mir::Op::CoroutineRequest).terminator.kind == mir::TermKind::Suspend);
        CHECK(ending(fn, mir::Op::CoroutineYield).terminator.kind == mir::TermKind::Suspend);
        CHECK(poll(compilation->module).operands.size() == 1);
        Diagnostics diagnostics;
        CHECK(mir::verify(compilation->module, diagnostics));
    }
    SECTION("a yield produces the element, not the request") {
        auto compilation = c();
        auto& fn = generator(compilation->module);
        auto made = ending(fn, mir::Op::CoroutineRequest).instructions.back().operands[0];
        ending(fn, mir::Op::CoroutineYield).instructions.back().operands = {made};
        rejected(compilation->module, "a yield produces the generator's element type");
    }
    SECTION("a request produces the request, not the element") {
        auto compilation = c();
        auto& fn = generator(compilation->module);
        auto element = ending(fn, mir::Op::CoroutineYield).instructions.back().operands[0];
        ending(fn, mir::Op::CoroutineRequest).instructions.back().operands = {element};
        rejected(compilation->module, "a request produces the effect's request type");
    }
    SECTION("its loop resumes it with its input") {
        auto compilation = c();
        auto& module = compilation->module;
        auto& main = module.functions[module.main.value];
        for (uint32_t i = 1; i < main.locals.size(); ++i) {
            if (main.locals[i].type == mir::builtin(mir::Builtin::I64)) {
                poll(module).operands = {mir::LocalId{i}};
                break;
            }
        }
        rejected(module, "resuming a suspending generator");
    }
    SECTION("its step value has three cases") {
        auto compilation = c();
        generator(compilation->module).coroutine->kind = cfg::CoroutineKind::Generator;
        rejected(compilation->module, "");
    }
    SECTION("its body returns no value") {
        auto compilation = c();
        generator(compilation->module).coroutine->kind = cfg::CoroutineKind::Requesting;
        rejected(compilation->module, "");
    }
}
TEST_CASE("coroutine shapes order their step cases", "[mir][hardening]") {
    using Kind = cfg::CoroutineKind;
    using Case = cfg::StepCase;
    static_assert(cfg::step_cases(Kind::Future) == 2 &&
                  cfg::step_tag(Kind::Future, Case::Pending) == 1);
    static_assert(cfg::step_cases(Kind::Generator) == 2 &&
                  cfg::step_tag(Kind::Generator, Case::Yielded) == 1);
    static_assert(cfg::step_cases(Kind::Yielding) == 2 &&
                  cfg::step_tag(Kind::Yielding, Case::Yielded) == 1);
    static_assert(cfg::step_cases(Kind::Requesting) == 2 &&
                  cfg::step_tag(Kind::Requesting, Case::Requested) == 1);
    static_assert(cfg::step_cases(Kind::AsyncRequesting) == 3 &&
                  cfg::step_tag(Kind::AsyncRequesting, Case::Pending) == 1 &&
                  cfg::step_tag(Kind::AsyncRequesting, Case::Requested) == 2);
    static_assert(cfg::step_cases(Kind::GeneratorRequesting) == 3 &&
                  cfg::step_tag(Kind::GeneratorRequesting, Case::Yielded) == 1 &&
                  cfg::step_tag(Kind::GeneratorRequesting, Case::Requested) == 2);
    static_assert(cfg::step_cases(Kind::AsyncGenerator) == 3 &&
                  cfg::step_tag(Kind::AsyncGenerator, Case::Pending) == 1 &&
                  cfg::step_tag(Kind::AsyncGenerator, Case::Yielded) == 2);
    static_assert(cfg::step_cases(Kind::YieldingRequesting) == 3 &&
                  cfg::step_tag(Kind::YieldingRequesting, Case::Yielded) == 1 &&
                  cfg::step_tag(Kind::YieldingRequesting, Case::Requested) == 2);
    static_assert(cfg::step_cases(Kind::AsyncGeneratorRequesting) == 4 &&
                  cfg::step_tag(Kind::AsyncGeneratorRequesting, Case::Yielded) == 2 &&
                  cfg::step_tag(Kind::AsyncGeneratorRequesting, Case::Requested) == 3);
    static_assert(!cfg::valid_coroutine_kind(Kind::Returns) &&
                  !cfg::valid_coroutine_kind(static_cast<Kind>(16)) &&
                  cfg::valid_coroutine_kind(Kind::AsyncGeneratorRequesting));
    constexpr auto policy = cfg::coroutine_policy(Kind::AsyncGenerator);
    static_assert(policy.context && !policy.input && policy.yields && !policy.returns_value &&
                  policy.fused && !policy.movable && !policy.requests);
    CHECK(std::string(cfg::coroutine_article(Kind::AsyncGenerator)) == "an ");
    CHECK(std::string(cfg::coroutine_article(Kind::Generator)) == "a ");
}
TEST_CASE("MIR rejects malformed async generator frames", "[mir][hardening][generators]") {
    auto c = [] {
        CompileOptions options;
        options.load_module = [](std::string_view name) -> ModuleLoadResult {
            ModuleLoadResult result;
            if (name != "core") {
                result.error = "unknown standard module";
                return result;
            }
            auto root = std::filesystem::path(YUGO_TEST_STDLIB) / "core";
            std::vector<std::filesystem::path> paths;
            for (const auto& entry : std::filesystem::directory_iterator(root)) {
                if (entry.path().extension() == ".yugo") {
                    paths.push_back(entry.path());
                }
            }
            std::sort(paths.begin(), paths.end());
            for (const auto& path : paths) {
                auto text = read_file(path, result.error);
                if (text) {
                    result.files.push_back({path.string(), *text});
                }
            }
            return result;
        };
        auto compilation = compile_for_host({{"mir-async-generator.yugo", R"(
import core
struct Bir: core.Future {
    typealias Output = Int
    var bekledi: Bool
    unsafe mutating func poll(_ context: borrowing core.Context) -> core.Poll<Int> {
        if self.bekledi {
            return .ready(1)
        }
        self.bekledi = true
        context.waker.wake()
        return .pending
    }
}
async func sayilar() -> yields Int {
    yield await Bir(bekledi: false)
    yield 66
}
async func topla() -> Int {
    var t = 0
    for await x in sayilar() {
        t += x
    }
    return t
}
func main() -> Int {
    return 67
}
)"}},
                                            options);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        return compilation;
    };
    auto generator = [](mir::Module& module) -> mir::Function& {
        for (auto& fn : module.functions) {
            if (fn.coroutine && fn.coroutine->kind == cfg::CoroutineKind::AsyncGenerator) {
                return fn;
            }
        }
        FAIL("missing async generator frame");
        throw std::logic_error("unreachable");
    };
    auto yielding = [](mir::Function& fn) -> mir::Block& {
        for (auto& block : fn.blocks) {
            if (!block.instructions.empty() &&
                block.instructions.back().op == mir::Op::CoroutineYield) {
                return block;
            }
        }
        FAIL("missing yield");
        throw std::logic_error("unreachable");
    };
    auto poll = [](mir::Module& module) -> mir::Instruction& {
        for (auto& fn : module.functions) {
            if (!fn.coroutine || fn.coroutine->kind != cfg::CoroutineKind::Future) {
                continue;
            }
            for (auto& block : fn.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == mir::Op::CoroutinePoll) {
                        return in;
                    }
                }
            }
        }
        FAIL("missing poll");
        throw std::logic_error("unreachable");
    };
    SECTION("the original program verifies") {
        auto compilation = c();
        auto& fn = generator(compilation->module);
        CHECK(yielding(fn).terminator.kind == mir::TermKind::Suspend);
        bool pending = false;
        for (size_t b = 2; b < fn.blocks.size(); ++b) {
            const auto& block = fn.blocks[b];
            pending |= block.terminator.kind == mir::TermKind::Suspend &&
                       (block.instructions.empty() ||
                        block.instructions.back().op != mir::Op::CoroutineYield);
        }
        CHECK(pending);
        CHECK(poll(compilation->module).operands.size() == 1);
        Diagnostics diagnostics;
        CHECK(mir::verify(compilation->module, diagnostics));
    }
    SECTION("a yield produces the element") {
        auto compilation = c();
        auto& fn = generator(compilation->module);
        auto& produce = yielding(fn).instructions.back();
        for (uint32_t i = 1; i < fn.locals.size(); ++i) {
            if (fn.locals[i].type != fn.locals[produce.operands[0].value].type &&
                fn.locals[i].type == mir::builtin(mir::Builtin::Bool)) {
                produce.operands = {mir::LocalId{i}};
                break;
            }
        }
        rejected(compilation->module, "a yield produces the generator's element type");
    }
    SECTION("its loop resumes it with the context") {
        auto compilation = c();
        auto& module = compilation->module;
        auto& in = poll(module);
        for (auto& fn : module.functions) {
            if (!fn.coroutine || fn.coroutine->kind != cfg::CoroutineKind::Future) {
                continue;
            }
            for (uint32_t i = 1; i < fn.locals.size(); ++i) {
                if (fn.locals[i].type == mir::builtin(mir::Builtin::I64)) {
                    in.operands = {mir::LocalId{i}};
                    break;
                }
            }
            break;
        }
        rejected(module, "resuming an async generator takes the current context");
    }
    SECTION("its step value has three cases") {
        auto compilation = c();
        generator(compilation->module).coroutine->kind = cfg::CoroutineKind::Generator;
        rejected(compilation->module, "");
    }
    SECTION("a requesting shape needs a fourth case") {
        auto compilation = c();
        generator(compilation->module).coroutine->kind =
            cfg::CoroutineKind::AsyncGeneratorRequesting;
        rejected(compilation->module, "");
    }
}
TEST_CASE("MIR rejects malformed suspending Yield<T> frames", "[mir][hardening][effects]") {
    auto c = [] {
        CompileOptions options;
        options.load_module = [](std::string_view name) -> ModuleLoadResult {
            ModuleLoadResult result;
            if (name != "core") {
                result.error = "unknown standard module";
                return result;
            }
            auto root = std::filesystem::path(YUGO_TEST_STDLIB) / "core";
            std::vector<std::filesystem::path> paths;
            for (const auto& entry : std::filesystem::directory_iterator(root)) {
                if (entry.path().extension() == ".yugo") {
                    paths.push_back(entry.path());
                }
            }
            std::sort(paths.begin(), paths.end());
            for (const auto& path : paths) {
                auto text = read_file(path, result.error);
                if (text) {
                    result.files.push_back({path.string(), *text});
                }
            }
            return result;
        };
        auto compilation = compile_for_host({{"mir-yielding-requesting.yugo", R"(
import core
effect Girdi {
    suspend func more() -> Int
}
func okuyucu() -> Int uses Yield<Int>, Girdi {
    yield await Girdi.more()
    return 7
}
func sayilar() -> yields Int uses Girdi {
    let k = await okuyucu()
    yield k
}
struct Sabit: Girdi {
    func more() -> Int { return 60 }
}
func main() -> Int {
    var total = 0
    provide Girdi = Sabit() {
        for x in sayilar() {
            total += x
        }
    }
    return total
}
)"}},
                                            options);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        return compilation;
    };
    auto helper = [](mir::Module& module) -> mir::Function& {
        for (auto& fn : module.functions) {
            if (fn.coroutine && fn.coroutine->kind == cfg::CoroutineKind::YieldingRequesting) {
                return fn;
            }
        }
        FAIL("missing suspending Yield<T> frame");
        throw std::logic_error("unreachable");
    };
    auto ending = [](mir::Function& fn, mir::Op op) -> mir::Block& {
        for (auto& block : fn.blocks) {
            if (!block.instructions.empty() && block.instructions.back().op == op) {
                return block;
            }
        }
        FAIL("missing instruction");
        throw std::logic_error("unreachable");
    };
    auto poll = [&](mir::Module& module) -> mir::Instruction& {
        auto frame = helper(module).coroutine->frame;
        for (auto& fn : module.functions) {
            for (auto& block : fn.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == mir::Op::CoroutinePoll &&
                        mir::place_type(module, fn, in.place) == frame) {
                        return in;
                    }
                }
            }
        }
        FAIL("missing poll");
        throw std::logic_error("unreachable");
    };
    SECTION("the original program verifies") {
        auto compilation = c();
        auto& fn = helper(compilation->module);
        CHECK(ending(fn, mir::Op::CoroutineRequest).terminator.kind == mir::TermKind::Suspend);
        CHECK(ending(fn, mir::Op::CoroutineYield).terminator.kind == mir::TermKind::Suspend);
        CHECK(poll(compilation->module).operands.size() == 1);
        Diagnostics diagnostics;
        CHECK(mir::verify(compilation->module, diagnostics));
    }
    SECTION("a request produces the request, not the element") {
        auto compilation = c();
        auto& fn = helper(compilation->module);
        auto element = ending(fn, mir::Op::CoroutineYield).instructions.back().operands[0];
        ending(fn, mir::Op::CoroutineRequest).instructions.back().operands = {element};
        rejected(compilation->module, "a request produces the effect's request type");
    }
    SECTION("its driver resumes it with its input") {
        auto compilation = c();
        poll(compilation->module).operands.clear();
        rejected(compilation->module, "");
    }
    SECTION("its step value has three cases") {
        auto compilation = c();
        helper(compilation->module).coroutine->kind = cfg::CoroutineKind::Yielding;
        rejected(compilation->module, "");
    }
    SECTION("it yields") {
        auto compilation = c();
        helper(compilation->module).coroutine->kind = cfg::CoroutineKind::Requesting;
        rejected(compilation->module, "");
    }
}
TEST_CASE("MIR rejects malformed simd vector contracts", "[mir][hardening][vector]") {
    auto c = program("func main() -> Int { return 67 }");
    auto& types = c->module.types;
    auto vector = [&](mir::TypeId lane, uint64_t count) {
        auto type = types.record("Vector");
        types.record(type).simd = true;
        types.record(type).fields.push_back({"lanes", types.array(lane, count), true, {}});
        return type;
    };
    auto f32 = mir::builtin(mir::Builtin::F32);
    SECTION("valid") {
        vector(f32, 3);
        vector(mir::builtin(mir::Builtin::Bool), 16);
        Diagnostics diagnostics;
        CHECK(mir::verify(c->module, diagnostics));
    }
    SECTION("one lane") {
        vector(f32, 1);
        rejected(c->module, "invalid simd vector contract");
    }
    SECTION("more than 64 bytes") {
        vector(mir::builtin(mir::Builtin::F64), 9);
        rejected(c->module, "invalid simd vector contract");
    }
    SECTION("immutable lanes") {
        types.record(vector(f32, 4)).fields[0].mutable_field = false;
        rejected(c->module, "invalid simd vector contract");
    }
    SECTION("a second field") {
        types.record(vector(f32, 4)).fields.push_back({"tag", f32, true, {}});
        rejected(c->module, "invalid simd vector contract");
    }
    SECTION("pointer lanes") {
        vector(types.pointer(f32, false, false), 2);
        rejected(c->module, "invalid simd vector contract");
    }
    SECTION("noncopyable") {
        types.record(vector(f32, 4)).noncopyable = true;
        rejected(c->module, "invalid simd vector contract");
    }
    SECTION("a tuple") {
        auto tuple = types.tuple({f32, f32});
        types.record(tuple).simd = true;
        rejected(c->module, "nominal record");
    }
}

TEST_CASE("MIR rejects lane-wise operations that could fail", "[mir][hardening][vector]") {
    const std::string source = R"(import simd
func ankara(_ a: simd.Vector<f32, 4>, _ s: f32) -> simd.Vector<f32, 4> { return a + s * a }
func izmir(_ a: simd.Vector<i32, 4>) -> simd.Vector<i32, 4> { return a & ~a }
func main() -> Int {
    let a: simd.Vector<f32, 4> = [1, 2, 3, 4]
    let b: simd.Vector<i32, 4> = [6, 7, 6, 7]
    return Int(ankara(a, 2)[0]) + Int(izmir(b)[1]) + 64
}
)";
    auto program = [](const std::string& text) {
        CompileOptions options;
        options.load_module = collection_test::library;
        auto c = compile_for_host({{"mir-lanes.yugo", text}}, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        return c;
    };
    auto lane = [](mir::Module& module, std::string_view name, mir::Op op) -> mir::Instruction& {
        for (auto& fn : module.functions) {
            if (fn.name.find(name) == std::string::npos) {
                continue;
            }
            for (auto& block : fn.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == op) {
                        return in;
                    }
                }
            }
        }
        FAIL("missing lane-wise instruction");
        throw std::logic_error("unreachable");
    };
    SECTION("the well-formed program verifies") {
        auto c = program(source);
        lane(c->module, "ankara", mir::Op::LaneBinary);
        lane(c->module, "izmir", mir::Op::LaneUnary);
        Diagnostics diagnostics;
        CHECK(mir::verify(c->module, diagnostics));
    }
    SECTION("checked") {
        auto c = program(source);
        lane(c->module, "ankara", mir::Op::LaneBinary).checked = true;
        rejected(c->module, "cannot fail");
    }
    SECTION("a float remainder") {
        auto c = program(source);
        lane(c->module, "ankara", mir::Op::LaneBinary).binary = mir::Binary::Remainder;
        rejected(c->module, "cannot fail");
    }
    SECTION("a comparison") {
        auto c = program(source);
        lane(c->module, "ankara", mir::Op::LaneBinary).binary = mir::Binary::Less;
        rejected(c->module, "cannot fail");
    }
    SECTION("an integer division") {
        auto c = program(source);
        lane(c->module, "izmir", mir::Op::LaneBinary).binary = mir::Binary::Divide;
        rejected(c->module, "cannot fail");
    }
    SECTION("a logical not of integer lanes") {
        auto c = program(source);
        lane(c->module, "izmir", mir::Op::LaneUnary).unary = mir::Unary::Not;
        rejected(c->module, "cannot fail");
    }
    SECTION("no vector operand") {
        auto c = program(source);
        auto& in = lane(c->module, "ankara", mir::Op::LaneBinary);
        in.operands = {mir::LocalId{2}, mir::LocalId{2}};
        rejected(c->module, "simd vector operands");
    }
    SECTION("an operand of another type") {
        auto c = program(source);
        auto& module = c->module;
        auto& in = lane(module, "izmir", mir::Op::LaneBinary);
        for (auto& fn : module.functions) {
            if (fn.name.find("izmir") != std::string::npos) {
                auto wrong = static_cast<uint32_t>(fn.locals.size());
                fn.locals.push_back({"", mir::builtin(mir::Builtin::I64), {}, true});
                in.operands[1] = mir::LocalId{wrong};
            }
        }
        rejected(module, "simd vector operands");
    }
    SECTION("a scalar result") {
        auto c = program(source);
        auto& module = c->module;
        auto& in = lane(module, "ankara", mir::Op::LaneBinary);
        for (auto& fn : module.functions) {
            if (fn.name.find("ankara") != std::string::npos) {
                fn.locals[in.result.value].type = mir::builtin(mir::Builtin::F32);
            }
        }
        rejected(module, "");
    }
}

TEST_CASE("MIR rejects malformed context slot contracts", "[mir][hardening][effects]") {
    const std::string source = R"(
import builtin
func main() -> Int {
    unsafe {
        let ohrid = builtin.raw_context_slot<Optional<Int>>(3)
        builtin.raw_replace<Optional<Int>>(ohrid, .some(67))
        switch builtin.raw_read_copy<Optional<Int>>(builtin.raw_as_const<Optional<Int>>(ohrid)) {
        case .some(let value): return value
        case .none: return 0
        }
    }
}
)";
    auto slot = [](mir::Function& fn) -> mir::Instruction& {
        for (auto& block : fn.blocks) {
            for (auto& in : block.instructions) {
                if (in.op == mir::Op::Raw && in.raw == cfg::RawOp::ContextSlot) {
                    return in;
                }
            }
        }
        FAIL("missing context slot");
        throw std::logic_error("unreachable");
    };
    SECTION("the well-formed program verifies") {
        auto c = program(source);
        Diagnostics diagnostics;
        CHECK(mir::verify(c->module, diagnostics));
    }
    auto retyped = [&](mir::TypeId element) {
        auto c = program(source);
        auto& fn = c->module.functions[c->module.main.value];
        auto& in = slot(fn);
        in.element_type.value = element.value;
        fn.locals[in.result.value].type = c->module.types.pointer(element, true);
        rejected(c->module, "raw operation differs");
    };
    SECTION("a slot holds an Optional, which starts as none") {
        retyped(mir::builtin(mir::Builtin::I64));
    }
    SECTION("a slot holds at most 32 bytes") {
        auto c = program(source);
        auto wide = c->module.types.optional(c->module.types.tuple(
            {mir::builtin(mir::Builtin::I64), mir::builtin(mir::Builtin::I64),
             mir::builtin(mir::Builtin::I64), mir::builtin(mir::Builtin::I64)}));
        auto& fn = c->module.functions[c->module.main.value];
        auto& in = slot(fn);
        in.element_type.value = wide.value;
        fn.locals[in.result.value].type = c->module.types.pointer(wide, true);
        rejected(c->module, "raw operation differs");
    }
}

TEST_CASE("MIR function types carry no evidence count", "[mir][hardening][effects]") {
    auto c = program(R"(
effect Clock { func monotonic() -> Int }
struct FixedClock: Clock { func monotonic() -> Int { return 67 } }
func tick_mostar(_ x: Int) -> Int uses Clock { return x + Clock.monotonic() }
func main() -> Int {
    let pointer: (Int) -> Int uses Clock = tick_mostar
    provide Clock = FixedClock() { return pointer(0) }
}
)");
    Diagnostics diagnostics;
    REQUIRE(mir::verify(c->module, diagnostics));
    // In MIR the handler is an ordinary `borrowing any Clock` parameter; a function type that
    // still counts it as evidence is Collect's representation leaking into MIR.
    bool found = false;
    for (uint32_t t = 1; t < c->module.types.size() && !found; ++t) {
        mir::TypeId id{t};
        if (c->module.types[id].kind == mir::TypeKind::Function &&
            c->module.types.function(id).parameters.size() == 2) {
            std::get<mir::FunctionType>(c->module.types[id].data).evidence = 1;
            found = true;
        }
    }
    REQUIRE(found);
    rejected(c->module, "");
}

TEST_CASE("MIR validates scoped iterator state and lending result contracts", "[mir][ranges]") {
    SECTION("lending requires an inout optional signature") {
        auto c = program("func main() -> Int { return 67 }");
        c->module.functions[c->module.main.value].disjoint_result = true;
        rejected(c->module, "lending iterator result");
    }
    SECTION("iterator return invariants cannot be omitted from hand built MIR") {
        auto c = collection_test::compile_source(R"(
import core
scoped struct Nis: core.Iterator {
    typealias Element = Int
    let left: MutRef<Int>
    let right: Ref<Int>
    mutating func next() -> Int? { return .some(self.right.pointee) }
}
func skopje(_ ankara: MutRef<Int>) -> Nis from ankara {
    let belgrade = borrow ankara.pointee
    return Nis(left: consume ankara, right: belgrade)
}
func main() { var belgrade = 67; let nis = skopje(inout belgrade); drop(nis) }
)",
                                                 false);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        for (auto& function : c->module.functions) {
            function.disjoint_result = false;
        }
        Diagnostics diagnostics;
        CHECK_FALSE(mir::check_borrows(c->module, diagnostics));
        REQUIRE_FALSE(diagnostics.all().empty());
        CHECK(diagnostics.all().front().code == "E0211");
    }
    SECTION("implicit scoped iterator storage requires its contract") {
        auto c = collection_test::compile_source(R"(
import core
func main() {
    var nis = [60, 7]
    let ankara = (inout nis).enumerate()
    for (i, x) in consume ankara { *x += i }
}
)");
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        bool changed = false;
        for (uint32_t i = 1; i < c->module.types.size(); ++i) {
            auto id = mir::TypeId{i};
            if (c->module.types[id].kind == mir::TypeKind::Record &&
                c->module.types.record(id).iterator_state && !c->module.types.record(id).scoped &&
                c->module.types.scoped(id)) {
                c->module.types.record(id).iterator_state = false;
                changed = true;
                break;
            }
        }
        REQUIRE(changed);
        rejected(c->module, "stored views require");
    }
}

TEST_CASE("record unpack verifies complete transfer and cannot bypass deinit",
          "[patterns][mir][hardening]") {
    auto c = program(R"(
struct Nis { let prvi: Int; let drugi: Int }
func main() -> Int {
    let Nis(drugi: mostar, prvi: istanbul) = Nis(prvi: 30, drugi: 37)
    return mostar + istanbul
}
)");
    auto find_unpack = [](mir::Module& module) -> mir::Instruction& {
        for (auto& block : module.functions[module.main.value].blocks) {
            for (auto& in : block.instructions) {
                if (in.op == mir::Op::Unpack) {
                    return in;
                }
            }
        }
        FAIL("missing record Unpack");
        return module.functions[module.main.value].blocks[1].instructions[0];
    };
    SECTION("missing field") {
        auto module = c->module;
        find_unpack(module).outputs.pop_back();
        rejected(module, "every aggregate field");
    }
    SECTION("duplicate destination") {
        auto module = c->module;
        auto& unpack = find_unpack(module);
        unpack.outputs[1] = unpack.outputs[0];
        rejected(module, "distinct");
    }
    SECTION("union") {
        auto module = c->module;
        auto& unpack = find_unpack(module);
        auto type = module.functions[module.main.value].locals[unpack.operands[0].value].type;
        module.types.record(type).union_layout = true;
        module.types.record(type).repr_c = true;
        // A union constructor initializes one member. Keep preceding MIR valid
        // so the verifier reaches the forbidden Unpack itself.
        for (auto& block : module.functions[module.main.value].blocks) {
            for (auto& in : block.instructions) {
                if (in.op == mir::Op::Construct &&
                    module.functions[module.main.value].locals[in.result.value].type == type) {
                    in.operands.resize(1);
                }
            }
        }
        rejected(module, "cannot bypass a destructor or union");
    }
    SECTION("destructor") {
        auto c = program(R"(
struct Nis { let prvi: Int; let drugi: Int; deinit { print(self.prvi) } }
func main() -> Int {
    let nis = Nis(prvi: 30, drugi: 37)
    return nis.prvi + nis.drugi
}
)");
        auto& function = c->module.functions[c->module.main.value];
        bool changed = false;
        for (auto& block : function.blocks) {
            for (size_t i = 0; i < block.instructions.size(); ++i) {
                const auto& in = block.instructions[i];
                if (in.op == mir::Op::Construct && in.operands.size() == 2) {
                    mir::Instruction unpack;
                    unpack.op = mir::Op::Unpack;
                    unpack.operands = {in.result};
                    unpack.outputs = in.operands;
                    block.instructions.insert(block.instructions.begin() + i + 1, unpack);
                    changed = true;
                    break;
                }
            }
        }
        REQUIRE(changed);
        rejected(c->module, "cannot bypass a destructor");
    }
}

TEST_CASE("MIR rejects zero-filled storage of values that cannot contain zero bits",
          "[mir][storage][hardening][zeroed]") {
    for (auto ohrid : {"StaticString", "Unique<Int>"}) {
        auto c = program("import builtin\nfunc main() -> Int {\n"
                         "let vardar = builtin.system_allocator()\n"
                         "let nis = builtin.storage_allocate<" +
                         std::string(ohrid) + ">(67, vardar)\nreturn 67\n}\n");
        bool changed = false;
        for (auto& fn : c->module.functions) {
            for (auto& block : fn.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == mir::Op::StorageAllocate) {
                        in.op = mir::Op::StorageAllocateZeroed;
                        changed = true;
                    }
                }
            }
        }
        REQUIRE(changed);
        rejected(c->module, "zero-filled storage requires an all-zero-valid element");
    }
}

TEST_CASE("MIR rejects storage transfers between distinct equal-layout element types",
          "[mir][storage][hardening][storage-layout]") {
    auto c = program(R"(import builtin
struct Kotor { let nis: Int }
struct Mostar { let nis: Int }
func main() -> Int {
    let ankara = builtin.system_allocator()
    guard case .some(var skopje) = builtin.storage_allocate<Kotor>(1, ankara) else { return 1 }
    guard case .some(var edirne) = builtin.storage_allocate<Kotor>(1, ankara) else { return 2 }
    guard case .some(var sarajevo) = builtin.storage_allocate<Mostar>(1, ankara) else { return 3 }
    guard case .some(var bursa) = builtin.storage_allocate<Mostar>(1, ankara) else { return 4 }
    if !builtin.storage_move<Kotor>(&skopje, &edirne) { return 5 }
    if !builtin.storage_move<Mostar>(&sarajevo, &bursa) { return 6 }
    return 67
}
)");
    bool izmir_changed = false;
    for (auto& kars : c->module.functions) {
        mir::Instruction* ohrid = nullptr;
        for (auto& bitola : kars.blocks) {
            for (auto& tirana : bitola.instructions) {
                if (tirana.op != mir::Op::StorageMove) {
                    continue;
                }
                if (!ohrid) {
                    ohrid = &tirana;
                } else {
                    tirana.operands[1] = ohrid->operands[1];
                    izmir_changed = true;
                }
            }
        }
    }
    REQUIRE(izmir_changed);
    rejected(c->module, "storage transfer requires a matching exclusive destination");
}

TEST_CASE("MIR checks the storage truncate, byte append and uninitialized extension contracts",
          "[mir][storage][hardening]") {
    const std::string source = R"(import builtin
func main() -> Int {
    let allocator = builtin.system_allocator()
    guard case .some(var bytes) = builtin.storage_allocate<u8>(4, allocator) else { return 1 }
    guard case .some(var numbers) = builtin.storage_allocate<Int>(4, allocator) else { return 2 }
    let pazar: [u8; 2] = [6, 7]
    let appended = builtin.storage_append_bytes(&bytes, builtin.read_span(pazar))
    guard case .ok(_) = builtin.storage_append<Int>(&numbers, 67) else { return 3 }
    let truncated = builtin.storage_truncate<Int>(&numbers, 0)
    guard case .some(var slots) = builtin.storage_allocate<Uninit<Int>>(4, allocator) else {
        return 5
    }
    let extended = builtin.storage_extend_uninit<Int>(&slots, 4)
    if appended && truncated && extended { return 67 }
    return 4
}
)";
    auto find = [](mir::Module& module, mir::Op op) -> mir::Instruction& {
        for (auto& fn : module.functions) {
            for (auto& block : fn.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == op) {
                        return in;
                    }
                }
            }
        }
        FAIL("missing operation");
        throw std::logic_error("unreachable");
    };
    SECTION("byte append takes the storage and a span") {
        auto c = program(source);
        find(c->module, mir::Op::StorageAppendBytes).operands.pop_back();
        rejected(c->module, "wrong number of operands");
    }
    SECTION("byte append copies only bytes") {
        auto c = program(source);
        find(c->module, mir::Op::StorageAppend).op = mir::Op::StorageAppendBytes;
        rejected(c->module, "byte append requires Storage<u8> and a ReadSpan<u8>");
    }
    SECTION("uninitialized extension takes the storage and a count") {
        auto c = program(source);
        find(c->module, mir::Op::StorageExtendUninit).operands.pop_back();
        rejected(c->module, "wrong number of operands");
    }
    SECTION("uninitialized extension adds only Uninit slots") {
        auto c = program(source);
        find(c->module, mir::Op::StorageTruncate).op = mir::Op::StorageExtendUninit;
        rejected(c->module, "uninitialized extension requires Storage<Uninit<T>>");
    }
    SECTION("truncation takes an Int count") {
        auto c = program(source);
        auto& truncate = find(c->module, mir::Op::StorageTruncate);
        truncate.operands[1] = truncate.operands[0];
        rejected(c->module, "operand and result types disagree");
    }
}
