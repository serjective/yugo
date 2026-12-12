#include "concurrency_support.h"
#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
static std::unique_ptr<Compilation> owners(std::string source, bool checking = true) {
    CompileOptions options;
    options.borrow_check = checking;
    options.load_module = collection_test::library;
    return compile_for_host({{"owners.yugo", std::move(source)}}, options);
}
// The same program on the thread-safe family: `sync.Shared`, `sync.Weak` and the sync
// functions that mirror core's.
static std::string sync_family(std::string source) {
    auto replace = [&](std::string_view from, std::string_view to) {
        for (size_t at = source.find(from); at != std::string::npos;
             at = source.find(from, at + to.size())) {
            source.replace(at, from.size(), to);
        }
    };
    replace("import core\n", "import core\nimport sync\n");
    for (auto name : {"shared", "share_unique", "take_unique", "downgrade", "upgrade"}) {
        replace("core." + std::string(name) + "<", "sync." + std::string(name) + "<");
    }
    replace("Shared<", "sync.Shared<");
    replace("Weak<", "sync.Weak<");
    return source;
}
static constexpr auto owner_program = R"(
import core
struct Resource { var number: Int; deinit { print(self.number) } }
struct Bundle { let owner: Shared<Resource>; let array: [Shared<Resource>; 2] }
enum Choice { case held(Shared<Resource>); case empty }
func checkExpired(_ weak: borrowing Weak<Resource>) {
    switch core.upgrade<Resource>(weak) {
    case .none: return
    case .some(let owner): assert(false)
    }
}
func value(_ owner: borrowing Shared<Resource>) -> Ref<Int> from owner { return borrow owner.pointee.number }
func main() -> Int {
    var unique = core.unique<Resource>(Resource(number: 60))
    unique.pointee.number = 67
    switch core.share_unique<Resource>(consume unique) {
    case .err(let original): return 1
    case .ok(let owner):
        let weak = core.downgrade<Resource>(owner)
        let weakCopy = weak
        switch core.upgrade<Resource>(weak) {
        case .none: return 2
        case .some(let upgraded): assert(upgraded.pointee.number == 67)
        }
        let bundle = Bundle(owner: owner, array: [owner, owner])
        let copy = bundle
        let choice = Choice.held(owner)
        let choiceCopy = choice
        assert(copy.array[1].pointee.number == 67)
        let ref = value(owner)
        assert(ref.pointee == 67)
        switch core.take_unique<Resource>(owner) {
        case .ok(let unexpected): return 3
        case .err(let original): assert(original.pointee.number == 67)
        }
        drop(choiceCopy)
        drop(choice)
        drop(copy)
        drop(bundle)
        switch core.take_unique<Resource>(consume owner) {
        case .err(let original): return 4
        case .ok(let taken):
            checkExpired(weakCopy)
            assert(taken.pointee.number == 67)
        }
        checkExpired(weak)
    }
    let second = core.shared<Resource>(Resource(number: 7))
    let weak = core.downgrade<Resource>(second)
    drop(second)
    checkExpired(weak)
    return 67
}
)";
TEST_CASE("owners preserve structural ARC copies weak expiration and payload identity",
          "[owners]") {
    for (auto [checking, atomic] :
         {std::pair{true, false}, {false, false}, {true, true}, {false, true}}) {
        CAPTURE(checking, atomic);
        auto c = owners(atomic ? sync_family(owner_program) : std::string(owner_program), checking);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.result == 67);
        CHECK(result.output == "67\n7\n");
#ifdef YUGO_HAS_LLVM
        for (unsigned optimization : {0u, 2u}) {
            TempDirectory directory;
            auto object = directory.path() / "owner.o";
            auto binary = directory.path() / "owner";
            auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                     {OutputKind::Object, optimization, true});
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(emitted.success);
            std::string error;
            REQUIRE(write_file(object, emitted.bytes, error));
            auto linked = run_process(
                {"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
            INFO(linked.err);
            REQUIRE(linked.ok());
            auto run = run_process({binary.string()});
            INFO(run.err);
            CHECK(run.exit_code == 67);
            CHECK(run.out == result.output);
        }
#endif
    }
}
TEST_CASE("plain and sync owners are distinct types that convert only through Unique",
          "[owners][diagnostics]") {
    struct Case {
        std::string_view body, message;
    };
    for (auto [body, message] : {
             Case{"let cesma: sync.Shared<Int> = core.shared(67)",
                  "expected 'sync.Shared<i64>', found 'Shared<i64>'"},
             Case{"let cesma: Shared<Int> = sync.shared(67)",
                  "expected 'Shared<i64>', found 'sync.Shared<i64>'"},
             Case{"let cesma = sync.shared(67); let slaba: Weak<Int> = sync.downgrade(cesma)",
                  "expected 'Weak<i64>', found 'sync.Weak<i64>'"},
             Case{"let cesma = core.shared(67); let slaba = sync.downgrade(cesma)", "sync.Shared"},
         }) {
        auto c = owners("import core\nimport sync\nfunc main() { " + std::string(body) + " }");
        auto text = c->diagnostics.render_text(c->sources);
        INFO(text);
        CHECK_FALSE(c->ok());
        CHECK(text.find(message) != std::string::npos);
    }
    auto arity =
        owners("import sync\nfunc sebilj(_ voda: sync.Shared<Int, Int>) {}\nfunc main() {}");
    auto text = arity->diagnostics.render_text(arity->sources);
    INFO(text);
    CHECK(text.find("E0219") != std::string::npos);
    CHECK(text.find("'sync.Shared' requires one payload type") != std::string::npos);
    // One payload moves between the families in place: unique, then shared again.
    auto moved = owners(R"(import core
import sync
func main() -> Int {
    let lokalna = core.shared(60)
    switch core.take_unique(consume lokalna) {
    case .err(_): return 1
    case .ok(let jedina):
        switch sync.share_unique(consume jedina) {
        case .err(_): return 2
        case .ok(let dijeljena):
            let slaba: sync.Weak<Int> = sync.downgrade(dijeljena)
            switch sync.upgrade(slaba) {
            case .none: return 3
            case .some(let opet): return *opet + 7
            }
        }
    }
}
)");
    INFO(moved->diagnostics.render_text(moved->sources));
    REQUIRE(moved->ok());
    auto result = mir::interpret(moved->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}
TEST_CASE("owner diagnostics distinguish mutability moves and borrowed payload lifetime",
          "[owners][diagnostics]") {
    for (auto source :
         {"import core\nfunc main() { let x = core.shared<Int>(67); x.pointee = 1 }",
          "import core\nfunc main() { let x = core.unique<Int>(67); x.pointee = 1 }",
          "import core\nfunc main() { let x = core.unique<Int>(67); let y = x }",
          "func invalid(_ x: Shared<MutRef<Int>>) {}",
          "func invalid(_ x: Weak<Int>) -> Int { return x.pointee }",
          "import builtin\nfunc main() { let callback = builtin.system_allocator }"}) {
        auto c = owners(source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code != "E0901");
    }
    for (auto source : {"import core\nfunc main() { let x = core.shared<Int>(67); let p = "
                        "borrow x.pointee; drop(x); print(p.pointee) }",
                        "import core\nfunc main() { var x = core.unique<Int>(67); let p = "
                        "borrow x.pointee; x.pointee = 1; print(p.pointee) }",
                        "import core\nfunc invalid(_ input: borrowing Int) -> Ref<Int> from input "
                        "{ let x = core.shared<Int>(67); "
                        "return borrow x.pointee }"}) {
        auto c = owners(source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK((c->diagnostics.all()[0].code == "E0211" || c->diagnostics.all()[0].code == "E0218"));
    }
    auto unchecked = owners("import core\nfunc main() { let x = core.shared<Int>(67); let p = "
                            "borrow x.pointee; drop(x); print(p.pointee) }",
                            false);
    INFO(unchecked->diagnostics.render_text(unchecked->sources));
    CHECK(unchecked->ok());
}
TEST_CASE("builtin primitive identity cannot be forged by spelling or a module loader",
          "[owners][mir]") {
    unsigned loads = 0;
    CompileOptions options;
    options.load_module = [&](std::string_view) -> ModuleLoadResult {
        ++loads;
        return {{}, "forged"};
    };
    auto c = compile_for_host({{"identity.yugo", R"(
import builtin
func system_allocator() -> Int { return 67 }
func main() -> Int { let handle = builtin.system_allocator(); return system_allocator() }
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(loads == 0);
    CHECK(mir::interpret(c->module).result == 67);
    auto owner = c->module.types.owner(mir::OwnerKind::Weak, mir::builtin(mir::Builtin::I64));
    for (auto& block : c->module.functions[c->module.main.value].blocks) {
        for (auto& instruction : block.instructions) {
            if (instruction.op == mir::Op::SystemAllocator) {
                c->module.functions[c->module.main.value].locals[instruction.result.value].type =
                    owner;
            }
        }
    }
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(c->module, diagnostics));
    CHECK(diagnostics.all()[0].code == "E0901");
}

TEST_CASE("trap in a return expression ends control flow without cleanup", "[owners]") {
    auto c = owners(R"(
import builtin
struct Resource { let id: Int; deinit { print(self.id) } }
func main() { let resource = Resource(id: 67); return builtin.trap("stopped") }
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    CHECK(result.error == "stopped");
    CHECK(result.output.empty());
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("source allocators preserve failed inputs and live until the final weak handle",
          "[owners][native][ffi]") {
    TempDirectory directory;
    auto c_source = directory.path() / "allocator.c";
    auto object = directory.path() / "program.o";
    auto binary = directory.path() / "program";
    std::string error;
    REQUIRE(write_file(c_source, R"(
#include <stdint.h>
#include <stdlib.h>
typedef struct Context { uint64_t fail, attempts, live; } Context;
static uint64_t destroyed;
void* new_context(uint64_t fail) {
    Context* c = calloc(1, sizeof(Context)); c->fail = fail; return c;
}
void* allocate(void* context, uint64_t size, uint64_t alignment) {
    Context* c = context;
    if (++c->attempts == c->fail) return 0;
    void* p = 0;
    if (posix_memalign(&p, alignment < sizeof(void*) ? sizeof(void*) : alignment, size ? size : 1)) return 0;
    ++c->live; return p;
}
void deallocate(void* context, void* p, uint64_t size, uint64_t alignment) {
    (void)size; (void)alignment; Context* c = context;
    if (!c->live) abort(); --c->live; free(p);
}
void destroy(void* context) {
    Context* c = context; if (c->live) abort(); ++destroyed; free(c);
}
uint64_t destruction_count(void) { return destroyed; }
)",
                       error));
    auto c = owners(R"(
import core
@extern("C") unsafe func new_context(_ fail: UInt) -> UnsafeMutablePointer<Void>
@extern("C") unsafe func allocate(_ context: UnsafeMutablePointer<Void>, _ size: UInt, _ alignment: UInt) -> UnsafeMutablePointer<Void>
@extern("C") unsafe func deallocate(_ context: UnsafeMutablePointer<Void>, _ pointer: UnsafeMutablePointer<Void>, _ size: UInt, _ alignment: UInt)
@extern("C") unsafe func destroy(_ context: UnsafeMutablePointer<Void>)
@extern("C") unsafe func destruction_count() -> UInt
struct Resource { let number: Int; deinit { print(self.number) } }
func make(_ fail: UInt) -> Allocator {
    unsafe {
        switch core.make_allocator(new_context(fail), allocate: allocate, deallocate: deallocate, destroy: destroy) {
        case .none: assert(false); return core.system_allocator()
        case .some(let allocator): return allocator
        }
    }
}
func failure(_ attempt: UInt) {
    let allocator = make(attempt)
    let resource = Resource(number: 67)
    switch core.try_shared<Resource>(consume resource, allocator: allocator) {
    case .ok(let unexpected): assert(false)
    case .err(let original): assert(original.number == 67)
    }
}
func main() -> Int {
    // A Shared is one allocation: its only allocation attempt is the one that can fail.
    failure(1)
    unsafe { assert(destruction_count() == 1) }
    let allocator = make(0)
    switch core.try_shared<Resource>(Resource(number: 7), allocator: allocator) {
    case .err(let original): return 1
    case .ok(let owner):
        let weak = core.downgrade<Resource>(owner)
        drop(allocator)
        drop(owner)
        unsafe { assert(destruction_count() == 1) }
        switch core.upgrade<Resource>(weak) {
        case .some(let unexpected): assert(false)
        case .none: print(60)
        }
        drop(weak)
        unsafe { assert(destruction_count() == 2) }
    }
    return 67
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                 {OutputKind::Object, optimization, true});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(emitted.success);
        REQUIRE(write_file(object, emitted.bytes, error));
        auto linked = run_process({"/usr/bin/cc", c_source.string(), object.string(),
                                   YUGO_TEST_RUNTIME, "-o", binary.string()});
        INFO(linked.err);
        REQUIRE(linked.ok());
        auto run = run_process({binary.string()});
        INFO(run.err);
        CHECK(run.exit_code == 67);
        CHECK(run.out == "67\n7\n60\n");
    }
}
#endif

TEST_CASE("repeated large values survive failed and successful owner allocation",
          "[owners][array-repeat][large-storage][native]") {
    const std::string sarajevo_source = R"(
import core
struct Izmir { let broj: Int; deinit { print(self.broj) } }
struct Vardar { var red: [u8; 2048]; let most: Shared<Izmir> }
func main() -> Int {
    let skopje = Vardar(red: [u8(60); 2048], most: core.shared(Izmir(broj: 7)))
    var nis = [skopje; 2]
    drop(skopje)
    nis[1].red[2047] = 67
    let ohrid = core.arena(capacity: 64)
    let bursa = core.arena_allocator(ohrid)
    guard case .err(let edirne) = core.try_unique(consume nis, allocator: bursa) else { return 1 }
    let kotor = core.unique(consume edirne)
    assert(kotor.pointee[0].red[2047] == 60)
    assert(kotor.pointee[1].red[2047] == 67)
    return Int(kotor.pointee[1].red[0]) + kotor.pointee[0].most.pointee.broj
}
)";
    concurrency_test::execute(sarajevo_source, {.output = "7\n"});
#ifdef YUGO_HAS_LLVM
    auto belgrade = collection_test::compile_source(sarajevo_source);
    REQUIRE(belgrade->ok());
    for (unsigned ankara_level : {0u, 2u}) {
        CAPTURE(ankara_level);
        auto sofia_ir = concurrency_test::llvm_ir(*belgrade, ankara_level);
        // The repeat seed, owner input and Result storage must all stay in memory.
        for (auto plovdiv_op : {"load ", "store "}) {
            for (auto varna_type : {"%Main.Vardar", "[2 x %Main.Vardar]", "{ i32, [514 x i64] }"}) {
                CAPTURE(plovdiv_op, varna_type);
                CHECK(sofia_ir.find(std::string(plovdiv_op) + varna_type) == std::string::npos);
            }
        }
        CHECK(sofia_ir.find("@llvm.memcpy") != std::string::npos);
    }
#endif
}

TEST_CASE("owner payloads sit at the fixed block offset for every alignment", "[owners][native]") {
    collection_test::execute(R"(
import core
import simd

protocol Kapija { func broj() -> Int }
struct Mostar: Kapija {
    let lanes: simd.Vector<f64, 8>
    var tag: u8
    func broj() -> Int { return Int(simd.sum_lanes(self.lanes)) + Int(self.tag) }
}
struct Prazno {}
struct Kula {
    var visina: u8
    let temelj: simd.Vector<f64, 8>
    deinit { print(Int(self.visina) + Int(simd.sum_lanes(self.temelj))) }
}

func main() -> Int {
    // 64-byte alignment: the payload starts one alignment unit past the control record.
    var siroki = core.unique(Mostar(lanes: [f64(2); 8], tag: 3))
    siroki.pointee.tag = 4
    let podijeljen = Shared<any Kapija>(core.shared(Mostar(lanes: [f64(1); 8], tag: 2)))
    let prazan = core.shared(Prazno())
    drop(prazan)
    let kula = core.shared(Kula(visina: 60, temelj: [f64(0); 8]))
    let slaba = core.downgrade(kula)
    // A remaining weak handle moves the payload to a new block on take_unique.
    var preuzeta = 0
    switch core.take_unique(consume kula) {
    case .err(_): return 1
    case .ok(var vlastita):
        vlastita.pointee.visina += 7
        preuzeta = Int(vlastita.pointee.visina)
        switch core.share_unique(consume vlastita) {
        case .err(_): return 2
        case .ok(let opet): preuzeta += Int(opet.pointee.visina) - 67
        }
    }
    if case .some(_) = core.upgrade(slaba) { return 3 }
    return siroki.pointee.broj() + podijeljen.pointee.broj() + preuzeta - 30
}
)");
}

TEST_CASE("owner blocks allocated and freed inline agree with the runtime's", "[owners][native]") {
    collection_test::execute(R"(
import core
import simd

var trace: Int = 0
func note(_ event: Int) { unsafe { trace = (trace &* 31) &+ event } }
struct Kale {
    let taslar: Int
    deinit { note(self.taslar) }
}
struct Kopru {
    var sol: Optional<Unique<Kopru>>
    var sag: Optional<Unique<Kopru>>
    let kale: Kale
}
struct Bos {}
// 16-byte alignment: allocated inline; 32: through the runtime.
struct Orta { let seritler: simd.Vector<f64, 2>; let kale: Kale }
struct Genis { let seritler: simd.Vector<f64, 4>; let kale: Kale }
func kopru(_ derinlik: Int, _ etiket: Int) -> Unique<Kopru> {
    if derinlik == 0 {
        return core.unique(Kopru(sol: .none, sag: .none, kale: Kale(taslar: etiket)))
    }
    return core.unique(Kopru(sol: .some(kopru(derinlik - 1, etiket * 2)),
        sag: .some(kopru(derinlik - 1, etiket * 2 + 1)), kale: Kale(taslar: etiket)))
}
func say(_ k: borrowing Kopru) -> Int {
    var total = k.kale.taslar
    if case .some(let sol) = borrow k.sol { total += say(*sol.pointee) }
    if case .some(let sag) = borrow k.sag { total += say(*sag.pointee) }
    return total
}
func main() -> Int {
    // A tree of system-allocator Uniques: every payload is destroyed once, children with
    // their parent's fields.
    let agac = kopru(3, 1)
    if say(*agac) != 120 { return 1 }
    drop(agac)
    // An explicit system allocator, a payload with no drop glue and an empty payload.
    switch core.try_unique(Kale(taslar: 20), allocator: core.system_allocator()) {
    case .err(_): return 2
    case .ok(let kale): if kale.pointee.taslar != 20 { return 3 }
    }
    var sayac = core.unique(66)
    sayac.pointee += 1
    if sayac.pointee != 67 { return 4 }
    let bos = core.unique(Bos())
    drop(bos)
    // Payload alignments on either side of malloc's 16 bytes.
    let orta = core.unique(Orta(seritler: [1.5, 2.5], kale: Kale(taslar: 21)))
    let genis = core.shared(Genis(seritler: [1.0, 2.0, 3.0, 4.0], kale: Kale(taslar: 22)))
    if Int(simd.sum_lanes(orta.pointee.seritler) + simd.sum_lanes(genis.pointee.seritler)) != 14 {
        return 5
    }
    drop(orta)
    drop(genis)
    // A Unique allocated inline becomes a Shared in place, which the runtime releases; a
    // weak handle then expires.
    switch core.share_unique(core.unique(Kale(taslar: 23))) {
    case .err(_): return 6
    case .ok(let paylasilan):
        let zayif = core.downgrade(paylasilan)
        drop(paylasilan)
        if case .some(_) = core.upgrade(zayif) { return 7 }
    }
    // take_unique with a weak handle moves the payload to a block the runtime allocates,
    // which the Unique's drop then frees.
    let ortak = core.shared(Kale(taslar: 24))
    let iz = core.downgrade(ortak)
    switch core.take_unique(consume ortak) {
    case .err(_): return 8
    case .ok(let tek): if tek.pointee.taslar != 24 { return 9 }
    }
    if case .some(_) = core.upgrade(iz) { return 10 }
    drop(iz)
    // A boxed consuming closure moves its environment out of the box.
    let bohca = core.unique({ [kale = Kale(taslar: 25)] consuming () -> Int in return kale.taslar })
    let bir_kez = Unique<any CallOnce<() -> Int>>(consume bohca)
    if (consume bir_kez)() != 25 { return 11 }
    // Arena owners take the runtime path both ways and leave the arena empty.
    let arena = core.arena(capacity: 4096)
    var icerde = 0
    provide core.Alloc = core.arena_allocator(arena) {
        let a = core.unique(Kale(taslar: 26))
        let b = kopru(1, 27)
        if core.reset_arena(arena) { return 12 }
        icerde = a.pointee.taslar + say(*b)
    }
    if !core.reset_arena(arena) { return 13 }
    if icerde != 26 + 27 + 54 + 55 { return 14 }
    let disarida = core.unique(Kale(taslar: 28))
    if !core.reset_arena(arena) { return 15 }
    drop(disarida)
    // Every payload destroyed once, in the order the runtime path destroys them.
    unsafe { if trace != 7679257992578510681 { return 16 } }
    return sayac.pointee
}
)");
}

#ifdef YUGO_TEST_INCLUDE
TEST_CASE("owner counts fail before they overflow 32 bits", "[owners][runtime][native]") {
    TempDirectory directory;
    auto source = directory.path() / "kotor.c";
    auto binary = directory.path() / "kotor";
    std::string error;
    REQUIRE(write_file(source, R"(
#include "yugo/runtime.h"
#include <stdio.h>
#include <string.h>
static void set_strong(YugoShared* owner, uint32_t count) {
    memcpy((unsigned char*)owner + YUGO_SHARED_STRONG_OFFSET, &count, sizeof count);
}
int main(int argc, char** argv) {
    YugoOwnerType type = {8, 8, 0};
    YugoShared* owner = _yugo_rt_shared_allocate(_yugo_rt_system_allocator(), &type);
    if (argc < 2 || !owner) {
        return 1;
    }
    set_strong(owner, 0x7fffffffu);
    if (argv[1][0] == 'r') {
        _yugo_rt_shared_retain(owner);
        uint32_t count;
        memcpy(&count, (unsigned char*)owner + YUGO_SHARED_STRONG_OFFSET, sizeof count);
        printf("%u\n", count);
        fflush(stdout);
        _yugo_rt_shared_retain(owner);
    } else {
        set_strong(owner, 0x80000000u);
        _yugo_rt_weak_upgrade(owner);
    }
    return 0;
}
)",
                       error));
    auto linked = run_process({"/usr/bin/cc", "-I", YUGO_TEST_INCLUDE, source.string(),
                               YUGO_TEST_RUNTIME, "-o", binary.string()});
    INFO(linked.err);
    REQUIRE(linked.ok());
    auto retained = run_process({binary.string(), "retain"});
    CHECK(retained.out == "2147483648\n");
    CHECK(retained.exit_code == 101);
    CHECK(retained.err.find("invalid or overflowing reference count") != std::string::npos);
    auto upgraded = run_process({binary.string(), "upgrade"});
    CHECK(upgraded.exit_code == 101);
    CHECK(upgraded.err.find("strong reference count overflow") != std::string::npos);
}
#endif

TEST_CASE("erased owners release through their witness descriptor", "[owners][native]") {
    collection_test::execute(R"(
import core
import simd

var iz: Int = 0
func zabelezi(_ dogadjaj: Int) { unsafe { iz = (iz &* 31) &+ dogadjaj } }
protocol Kapija { func broj() -> Int }
protocol Kula: Kapija {}
struct Sebilj: Kula {
    let seritler: simd.Vector<f64, 8>
    let oznaka: Int
    func broj() -> Int { return self.oznaka + Int(simd.sum_lanes(self.seritler)) }
    deinit { zabelezi(self.oznaka) }
}
struct Han: Kapija {
    let oznaka: Int
    func broj() -> Int { return self.oznaka }
    deinit { zabelezi(self.oznaka) }
}
func main() -> Int {
    let paylasilan = Shared<any Kapija>(core.shared(Sebilj(seritler: [f64(0); 8], oznaka: 1)))
    let zayif = core.downgrade<any Kapija>(paylasilan)
    let kopya = paylasilan
    drop(paylasilan)
    drop(kopya)
    if case .some(_) = core.upgrade(zayif) { return 1 }
    drop(zayif)
    let kula = Unique<any Kula>(core.unique(Sebilj(seritler: [f64(1); 8], oznaka: 2)))
    let kapija = Unique<any Kapija>(consume kula)
    if kapija.pointee.broj() != 10 { return 2 }
    drop(kapija)
    let ortak = Shared<any Kapija>(core.shared(Han(oznaka: 3)))
    let trag = core.downgrade<any Kapija>(ortak)
    switch core.take_unique(consume ortak) {
    case .err(_): return 3
    case .ok(let tek): if tek.pointee.broj() != 3 { return 4 }
    }
    if case .some(_) = core.upgrade(trag) { return 5 }
    drop(trag)
    let kutija = core.unique({ [han = Han(oznaka: 4)] consuming () -> Int in return han.oznaka })
    let jednom = Unique<any CallOnce<() -> Int>>(consume kutija)
    drop(jednom)
    let arena = core.arena(capacity: 4096)
    provide core.Alloc = core.arena_allocator(arena) {
        let a = Shared<any Kapija>(core.shared(Sebilj(seritler: [f64(2); 8], oznaka: 5)))
        let b = Unique<any Kapija>(core.unique(Han(oznaka: 6)))
        let w = core.downgrade<any Kapija>(a)
        if a.pointee.broj() + b.pointee.broj() != 27 { return 6 }
        drop(a)
        drop(b)
        if core.reset_arena(arena) { return 7 }
        drop(w)
    }
    if !core.reset_arena(arena) { return 8 }
    unsafe { if iz != 30569571 { return 9 } }
    return 67
}
)");
}
