#include "borrow_harness.h"
#include "collection_support.h"
#include "yugo/cfg/loans.h"
#include "yugo/verify.h"

using namespace yugo;
using namespace yugo::test;
using E = BorrowExpectation;

TEST_CASE("call access inference bounds path depth and scales with helper chains",
          "[borrowing][access-summaries][access-work]") {
    size_t previous_work = 0;
    for (unsigned count : {16u, 64u, 256u}) {
        std::string source = "struct BalkanPair { var belgrade: Int; var ankara: Int }\n";
        for (unsigned i = 0; i < count; ++i) {
            source += "func izmir" + std::to_string(i) + "(_ bursa: inout BalkanPair) { ";
            source +=
                i + 1 == count ? "bursa.ankara += 1" : "izmir" + std::to_string(i + 1) + "(&bursa)";
            source += " }\n";
        }
        source += R"(func sarajevo(_ bursa: inout BalkanPair) -> Int {
            let edirne = borrow bursa.belgrade
            izmir0(&bursa)
            return edirne.pointee
        })";
        auto c = borrow_compile(source, false);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        cfg::borrow::Report report;
        Diagnostics diagnostics;
        REQUIRE(cfg::check_borrows(c->module, diagnostics, &report));
        CAPTURE(count, report.access_work, report.access_regions);
        CHECK(report.access_regions >= count);
        CHECK(report.access_work > previous_work);
        if (previous_work) {
            CHECK(report.access_work < previous_work * 6);
        }
        previous_work = report.access_work;
    }
    for (unsigned depth : {8u, 32u, 33u}) {
        std::string source, field = "self";
        for (unsigned i = 0; i < depth; ++i) {
            source += "struct Balkan" + std::to_string(i) + " { var ankara: ";
            source += i == 0 ? "Int" : "Balkan" + std::to_string(i - 1);
            source += " }\n";
            field += ".ankara";
        }
        source.erase(source.rfind(" }"));
        source += "; var belgrade: Int; mutating func advance() { " + field + " += 1 } }\n";
        source += "func sarajevo(_ bursa: inout Balkan" + std::to_string(depth - 1) + R"() -> Int {
            let edirne = borrow bursa.belgrade
            bursa.advance()
            return edirne.pointee
        })";
        auto c = borrow_compile(source, false);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        cfg::borrow::Report report;
        Diagnostics diagnostics;
        bool valid = cfg::check_borrows(c->module, diagnostics, &report);
        CAPTURE(depth, report.access_work, report.access_regions);
        INFO(diagnostics.render_text(c->sources));
        CHECK(valid == (depth <= 32));
        if (!valid) {
            REQUIRE(!diagnostics.all().empty());
            CHECK(diagnostics.all().front().code == "E0211");
        }
    }
}

namespace {
const std::string balkan_pair = R"(
struct BalkanPair { var belgrade: Int; var ankara: Int }
func sarajevo(_ balkan: borrowing BalkanPair) -> Ref<Int> from balkan.belgrade {
    return borrow balkan.belgrade
}
)";
const std::string bosphorus_reader = R"(
import builtin
struct BosphorusReader {
    var bytes: [u8; 3]
    var cursor: Int
    func view() -> ReadSpan<u8> from self.bytes { return builtin.read_span(self.bytes) }
    mutating func advance() { self.cursor += 1 }
}
)";
}

TEST_CASE("input paths retain only the selected storage", "[borrowing][input-paths]") {
    const std::vector<BorrowCase> cases{
        {"belgrade sibling", balkan_pair + R"(func main() -> Int {
            var bursa = BalkanPair(belgrade: 67, ankara: 0)
            let edirne = sarajevo(bursa); bursa.ankara = 1; return edirne.pointee
        })",
         E::ValidBoth, "", 67},
        {"belgrade write", balkan_pair + R"(func main() -> Int {
            var bursa = BalkanPair(belgrade: 67, ankara: 0)
            let edirne = sarajevo(bursa); bursa.belgrade = 1; return edirne.pointee
        })",
         E::BorrowViolation, "E0211"},
        {"belgrade replacement", balkan_pair + R"(func main() -> Int {
            var bursa = BalkanPair(belgrade: 67, ankara: 0)
            let edirne = sarajevo(bursa)
            bursa = BalkanPair(belgrade: 0, ankara: 1); return edirne.pointee
        })",
         E::BorrowViolation, "E0211"},
        {"ankara false source", R"(
            struct BalkanPair { var belgrade: Int; var ankara: Int }
            func sarajevo(_ balkan: borrowing BalkanPair) -> Ref<Int> from balkan.belgrade {
                return borrow balkan.ankara
            })",
         E::BorrowViolation, "E0218"},
        {"edirne nested tuple", R"(
            struct BalkanPair { var belgrade: (Int, Int); var ankara: Int }
            func sarajevo(_ balkan: borrowing BalkanPair) -> Ref<Int> from balkan.belgrade.0 {
                return borrow balkan.belgrade.0
            }
            func main() -> Int {
                var bursa = BalkanPair(belgrade: (67, 0), ankara: 0)
                let edirne = sarajevo(bursa); bursa.belgrade.1 = 1; return edirne.pointee
            })",
         E::ValidBoth, "", 67},
        {"bursa two sources", R"(
            struct BalkanPair { var belgrade: Int; var ankara: Int }
            func sarajevo(_ balkan: borrowing BalkanPair, _ edirne: Bool) -> Ref<Int>
                from (balkan.belgrade, balkan.ankara) {
                if edirne { return borrow balkan.belgrade }; return borrow balkan.ankara
            }
            func main() -> Int {
                let bursa = BalkanPair(belgrade: 67, ankara: 0)
                return sarajevo(bursa, true).pointee
            })",
         E::ValidBoth, "", 67},
        {"varna labelled fields", R"(
            struct BalkanPair { var belgrade: Int; var ankara: Int }
            scoped struct BalkanViews { let edirne: Ref<Int>; let bursa: Ref<Int> }
            func sarajevo(_ balkan: borrowing BalkanPair) -> BalkanViews
                from (edirne: balkan.belgrade, bursa: balkan.ankara) {
                return BalkanViews(edirne: borrow balkan.belgrade, bursa: borrow balkan.ankara)
            }
            func main() -> Int {
                var varna = BalkanPair(belgrade: 67, ankara: 0)
                let tirana = sarajevo(varna); varna.ankara = 1; return tirana.edirne.pointee
            })",
         E::ValidBoth, "", 67},
        {"ankara typed function", balkan_pair + R"(func main() -> Int {
            let izmir: (balkan: borrowing BalkanPair) -> Ref<Int> from balkan.belgrade = sarajevo
            var bursa = BalkanPair(belgrade: 67, ankara: 0)
            let edirne = izmir(bursa); bursa.ankara = 1; return edirne.pointee
        })",
         E::ValidBoth, "", 67},
        {"izmir aliased function signature", balkan_pair + R"(
            typealias Izmir = (balkan: borrowing BalkanPair) -> Ref<Int> from balkan.belgrade
            func edirne(_ ankara: Izmir, _ bursa: borrowing BalkanPair) -> Ref<Int>
                from bursa.belgrade { return ankara(bursa) }
            func main() -> Int {
                var bursa = BalkanPair(belgrade: 67, ankara: 0)
                let izmir: Izmir = sarajevo
                let varna = edirne(izmir, bursa)
                bursa.ankara = 1
                return varna.pointee
            })",
         E::ValidBoth, "", 67},
        {"izmir labelled aliased signature", R"(
            struct BalkanPair { var belgrade: Int; var ankara: Int }
            scoped struct BalkanViews { let edirne: Ref<Int>; let bursa: Ref<Int> }
            typealias Izmir = (balkan: borrowing BalkanPair) -> BalkanViews from (
                edirne: balkan.belgrade, bursa: balkan.ankara)
            func sarajevo(_ balkan: borrowing BalkanPair) -> BalkanViews
                from (edirne: balkan.belgrade, bursa: balkan.ankara) {
                return BalkanViews(edirne: borrow balkan.belgrade, bursa: borrow balkan.ankara)
            }
            func edirne(_ ankara: Izmir, _ bursa: borrowing BalkanPair) -> BalkanViews
                from (edirne: bursa.belgrade, bursa: bursa.ankara) { return ankara(bursa) }
            func main() -> Int {
                var bursa = BalkanPair(belgrade: 67, ankara: 0)
                let izmir: Izmir = sarajevo
                let varna = edirne(izmir, bursa)
                bursa.ankara = 1
                return varna.edirne.pointee
            })",
         E::ValidBoth, "", 67},
        {"edirne selected descriptor", R"(
            scoped struct BalkanPair { let belgrade: Ref<Int>; let ankara: Ref<Int> }
            func sarajevo(_ balkan: borrowing BalkanPair) -> Ref<Int> from balkan.belgrade {
                return balkan.belgrade
            }
            func main() -> Int {
                let bursa = 67; var varna = 0
                let izmir = BalkanPair(belgrade: borrow bursa, ankara: borrow varna)
                let edirne = sarajevo(izmir); varna = 1; return edirne.pointee
            })",
         E::ValidBoth, "", 67},
        {"edirne aliased descriptors", R"(
            scoped struct BalkanPair { let belgrade: Ref<Int>; let ankara: Ref<Int> }
            func sarajevo(_ balkan: borrowing BalkanPair) -> Ref<Int> from balkan.belgrade {
                return balkan.belgrade
            }
            func main() -> Int {
                var bursa = 67
                let izmir = BalkanPair(belgrade: borrow bursa, ankara: borrow bursa)
                let edirne = sarajevo(izmir); bursa = 1; return edirne.pointee
            })",
         E::BorrowViolation, "E0211"},
        {"edirne wrong descriptor", R"(
            scoped struct BalkanPair { let belgrade: Ref<Int>; let ankara: Ref<Int> }
            func sarajevo(_ balkan: borrowing BalkanPair) -> Ref<Int> from balkan.belgrade {
                return balkan.ankara
            })",
         E::BorrowViolation, "E0218"},
        {"ankara closure", balkan_pair + R"(func main() -> Int {
            let izmir = { [] (balkan: borrowing BalkanPair) -> Ref<Int> from balkan.belgrade in
                return borrow balkan.belgrade
            }
            var bursa = BalkanPair(belgrade: 67, ankara: 0)
            let edirne = izmir(bursa); bursa.ankara = 1; return edirne.pointee
        })",
         E::ValidBoth, "", 67},
        {"belgrade missing field", R"(
            struct BalkanPair { var belgrade: Int }
            func sarajevo(_ balkan: borrowing BalkanPair) -> Ref<Int> from balkan.ankara {
                return borrow balkan.belgrade
            })",
         E::MandatoryViolation, "E0217"},
        {"belgrade array path", R"(
            func sarajevo(_ balkan: borrowing [Int; 2]) -> Ref<Int> from balkan.0 {
                return borrow balkan[0]
            })",
         E::MandatoryViolation, "E0217"},
        {"belgrade duplicate path", R"(
            struct BalkanPair { var belgrade: Int }
            func sarajevo(_ balkan: borrowing BalkanPair) -> Ref<Int>
                from (balkan.belgrade, balkan.belgrade) { return borrow balkan.belgrade }
            )",
         E::MandatoryViolation, "E0217"},
        {"belgrade owned source", R"(
            struct BalkanPair { var belgrade: Int }
            func sarajevo(_ balkan: BalkanPair) -> Ref<Int> from balkan.belgrade {
                return borrow balkan.belgrade
            })",
         E::MandatoryViolation, "E0217"},
        {"belgrade private public source", R"(
            public struct BalkanPair {
                private var belgrade: Int
                public func sarajevo() -> Ref<Int> from self.belgrade { return borrow self.belgrade }
            })",
         E::MandatoryViolation, "E0217"},
    };
    for (const auto& test : cases) {
        check_borrow_case(test);
    }
}

TEST_CASE("input paths are mandatory MIR structure", "[borrowing][input-paths][mir]") {
    auto c = borrow_compile(balkan_pair + R"(func main() -> Int {
        let bursa = BalkanPair(belgrade: 67, ankara: 0); return sarajevo(bursa).pointee
    })",
                            false);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    bool mutated = false;
    for (auto& function : c->module.functions) {
        if (!function.borrow_contract.sources.empty() &&
            !function.borrow_contract.sources[0].path.empty()) {
            function.borrow_contract.sources[0].path[0] = 67;
            mutated = true;
            break;
        }
    }
    REQUIRE(mutated);
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(c->module, diagnostics));
}

TEST_CASE("label suggestions retain source field spelling",
          "[borrowing][input-paths][diagnostics]") {
    for (bool checking : {true, false}) {
        auto c = borrow_compile(R"(
            struct BalkanPair { var belgrade: Int; var ankara: Int }
            scoped struct BalkanViews { let edirne: Ref<Int>; let bursa: Ref<Int> }
            func sarajevo(_ balkan: borrowing BalkanPair) -> BalkanViews
                from (edirne: balkan.belgrade) {
                return BalkanViews(edirne: borrow balkan.belgrade, bursa: borrow balkan.ankara)
            }
        )",
                                checking);
        REQUIRE_FALSE(c->ok());
        bool found = false;
        for (const auto& diagnostic : c->diagnostics.all()) {
            for (const auto& fix : diagnostic.fixes) {
                CHECK_FALSE(fix.machine_applicable);
                CHECK(fix.replacement.find("balkan.belgrade") != std::string::npos);
                found = true;
            }
        }
        CHECK(found);
    }
}

TEST_CASE("inferred method accesses preserve sibling views", "[borrowing][access-summaries]") {
    check_native_parity(bosphorus_reader + R"(func main() -> Int {
        var sarajevo = BosphorusReader(bytes: [67, 68, 69], cursor: 0)
        let bosphorus = sarajevo.view(); sarajevo.advance()
        assert(sarajevo.cursor == 1); return Int(bosphorus[0])
    })",
                        67);
    check_borrow_case({"bosphorus byte conflict", bosphorus_reader + R"(func main() -> Int {
        var sarajevo = BosphorusReader(bytes: [67, 68, 69], cursor: 0)
        let bosphorus = sarajevo.view(); sarajevo.bytes[0] = 1; return Int(bosphorus[0])
    })",
                       E::BorrowViolation, "E0211"});
}

TEST_CASE("call summaries compose conservatively across bodies", "[borrowing][access-summaries]") {
    struct Case {
        std::string name, body, helpers;
        E expectation;
    };
    const std::vector<Case> cases{
        {"edirne direct", "self.ankara += 1", "", E::ValidBoth},
        {"edirne shared read", "self.ankara = self.belgrade", "", E::ValidBoth},
        {"edirne field helper", "edirne(&self.ankara)",
         "func edirne(_ bursa: inout Int) { bursa += 1 }", E::ValidBoth},
        {"edirne whole helper", "edirne(&self)",
         "func edirne(_ bursa: inout BalkanCounter) { bursa.ankara += 1 }", E::ValidBoth},
        {"edirne widened write", "self.belgrade += 1; self.ankara += 1", "", E::BorrowViolation},
        {"edirne union of branches",
         "if self.ankara == 0 { self.ankara = 1 } else { self.belgrade = 1 }", "",
         E::BorrowViolation},
        {"edirne whole local alias", "let bursa = inout self; bursa.pointee.ankara += 1", "",
         E::BorrowViolation},
        {"edirne recursive whole", "edirne(&self, false)", R"(
            func edirne(_ bursa: inout BalkanCounter, _ varna: Bool) {
                bursa.ankara += 1; if varna { edirne(&bursa, false) }
            })",
         E::BorrowViolation},
        {"edirne recursive field", "edirne(&self.ankara, false)", R"(
            func edirne(_ bursa: inout Int, _ varna: Bool) {
                bursa += 1; if varna { edirne(&bursa, false) }
            })",
         E::ValidBoth},
        {"edirne indirect whole", R"(let izmir: (inout BalkanCounter) -> Void = edirne
            izmir(&self))",
         "func edirne(_ bursa: inout BalkanCounter) { bursa.ankara += 1 }", E::BorrowViolation},
        {"edirne indirect field", R"(let izmir: (inout Int) -> Void = edirne
            izmir(&self.ankara))",
         "func edirne(_ bursa: inout Int) { bursa += 1 }", E::ValidBoth},
    };
    for (const auto& test : cases) {
        auto source = std::string(R"(
            struct BalkanCounter {
                var belgrade: Int
                var ankara: Int
                func view() -> Ref<Int> from self.belgrade { return borrow self.belgrade }
                mutating func advance() { )") +
                      test.body + " }\n}\n" + test.helpers + R"(
            func main() -> Int {
                var sarajevo = BalkanCounter(belgrade: 67, ankara: 0)
                let bosphorus = sarajevo.view(); sarajevo.advance(); return bosphorus.pointee
            })";
        check_borrow_case({test.name, source, test.expectation,
                           test.expectation == E::BorrowViolation ? "E0211" : "", 67});
    }
    check_borrow_case({"bursa overlapping call arguments", R"(
        struct BalkanPair { var belgrade: Int; var ankara: Int }
        func edirne(_ bursa: inout BalkanPair, _ varna: borrowing Int) {
            bursa.ankara = varna
        }
        func main() { var izmir = BalkanPair(belgrade: 67, ankara: 0)
            edirne(&izmir, izmir.belgrade)
        })",
                       E::BorrowViolation, "E0211"});
    check_borrow_case({"bursa broad declared return", R"(
        struct BalkanPair {
            var belgrade: Int; var ankara: Int
            func view() -> Ref<Int> from self { return borrow self.belgrade }
            mutating func advance() { self.ankara += 1 }
        }
        func main() -> Int { var izmir = BalkanPair(belgrade: 67, ankara: 0)
            let edirne = izmir.view(); izmir.advance(); return edirne.pointee
        })",
                       E::BorrowViolation, "E0211"});
    check_native_parity(R"(
        struct BalkanPair {
            var belgrade: Int; var ankara: Int
            mutating func view() -> MutRef<Int> from self.belgrade { return inout self.belgrade }
            func count() -> Int { return self.ankara }
        }
        func main() -> Int { var izmir = BalkanPair(belgrade: 60, ankara: 7)
            let edirne = izmir.view(); let varna = izmir.count()
            edirne.pointee += varna; return edirne.pointee
        })",
                        67);
}

TEST_CASE("restricted call addresses cannot gain other uses",
          "[borrowing][access-summaries][mir]") {
    auto c = borrow_compile(balkan_pair + R"(func main() -> Int {
        let bursa = BalkanPair(belgrade: 67, ankara: 0); return sarajevo(bursa).pointee
    })",
                            false);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto& function = c->module.functions[c->module.main.value];
    bool mutated = false;
    for (auto& block : function.blocks) {
        for (size_t i = 0; i < block.instructions.size(); ++i) {
            auto& address = block.instructions[i];
            if (!address.call_access.callee) {
                continue;
            }
            SECTION("invalid input binding") {
                address.call_access.input = 67;
            }
            SECTION("copy escapes the one-call restriction") {
                auto local = address.result;
                auto copied = cfg::LocalId{static_cast<uint32_t>(function.locals.size())};
                auto data = function.locals[local.value];
                data.name = "edirne_escape";
                function.locals.push_back(data);
                cfg::Instruction load;
                load.op = cfg::Op::Load;
                load.place = {local, {}};
                load.result = copied;
                load.span = address.span;
                block.instructions.insert(
                    block.instructions.begin() + static_cast<ptrdiff_t>(i + 1), std::move(load));
            }
            mutated = true;
            break;
        }
        if (mutated) {
            break;
        }
    }
    REQUIRE(mutated);
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(c->module, diagnostics));
    CHECK(diagnostics.render_text(c->sources).find("call-restricted address") != std::string::npos);
}

TEST_CASE("precise borrowing crosses source modules without exposing private access fields",
          "[borrowing][access-summaries][modules]") {
    for (int variant = 0; variant < 3; ++variant) {
        auto library = std::string(R"(public struct BalkanPair {
            public var belgrade: Int
            private var ankara: Int
            )") + (variant == 1 ? "private var ohrid: Int\n" : "") +
                       R"(
            public static func make() -> BalkanPair {
                return BalkanPair(belgrade: 67, ankara: 0)PLACEHOLDER
            }
            public func view() -> Ref<Int> from self.belgrade { return borrow self.belgrade }
            public mutating func advance() { self.ankara += 1; WIDEN }
        })";
        auto at = library.find(")PLACEHOLDER");
        library.replace(at, std::string(")PLACEHOLDER").size(), variant == 1 ? ", ohrid: 0)" : ")");
        at = library.find("WIDEN");
        library.replace(at, std::string("WIDEN").size(), variant == 2 ? "self.belgrade += 1" : "");
        for (bool checking : {true, false}) {
            CompileOptions options;
            options.borrow_check = checking;
            options.load_module = [library](std::string_view) -> ModuleLoadResult {
                return {{{"Istanbul/pair.yugo", library}}, {}};
            };
            auto c = compile_for_host({{"main.yugo", R"(import Istanbul
                func main() -> Int {
                    var izmir = Istanbul.BalkanPair.make()
                    let edirne = izmir.view(); izmir.advance(); return edirne.pointee
                })"}},
                                      options);
            INFO(variant);
            INFO(checking);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok() == (variant != 2 || !checking));
            if (variant != 2) {
                auto run = mir::interpret(c->module);
                REQUIRE(run.ok());
                CHECK(run.result == 67);
            } else if (checking) {
                CHECK(c->diagnostics.all().front().code == "E0211");
                CHECK(c->diagnostics.render_json(c->sources).find("callee accesses") !=
                      std::string::npos);
            }
        }
    }
}

TEST_CASE("generic nominal fields keep declared source paths",
          "[borrowing][input-paths][generics]") {
    check_borrow_case({"bursa generic record", R"(
        struct BalkanPair<T: Copyable> {
            var belgrade: T; var ankara: Int
            mutating func advance() { self.ankara += 1 }
        }
        func sarajevo<T: Copyable>(_ balkan: borrowing BalkanPair<T>) -> Ref<T>
            from balkan.belgrade { return borrow balkan.belgrade }
        func main() -> Int {
            var bursa = BalkanPair<Int>(belgrade: 67, ankara: 0)
            let edirne = sarajevo(bursa); bursa.advance(); return edirne.pointee
        })",
                       E::ValidBoth, "", 67});
}

TEST_CASE("guard forwarding retains shared owner permission",
          "[borrowing][access-summaries][guards]") {
    collection_test::execute(R"(import core
        func edirne(_ held: MutexGuard<Int>, _ bursa: borrowing Mutex<Int>) -> MutexGuard<Int>
            from bursa {
            drop(held)
            return core.lock_mutex(bursa)
        }
        func main() -> Int {
            let bursa = core.mutex<Int>(67)
            let held = core.lock_mutex(bursa)
            let ankara = edirne(consume held, bursa)
            return ankara.pointee
        }
    )");
}

#ifdef YUGO_TEST_Z3
TEST_CASE("precise calls preserve verified view snapshots",
          "[borrowing][access-summaries][verification]") {
    const std::string source = R"(import core
struct BosphorusReader {
    private var bytes: [u8; 3]
    private var cursor: Int
    invariant self.cursor <= 67
    @verify
    static func create() -> BosphorusReader
        ensures result.bytes[0] == 67
        ensures result.cursor == 0
    { return BosphorusReader(bytes: [67, 68, 69], cursor: 0) }
    @verify
    func position() -> Int ensures result == self.cursor { return self.cursor }
    @verify
    func view() -> ReadSpan<u8> from self.bytes
        ensures result.count == 3
        ensures result[0] == self.bytes[0]
    { return core.read_span(self.bytes) }
    @verify
    mutating func advance()
        requires self.cursor < 67
        modifies self.cursor
        ensures self.cursor == old(self.cursor) + 1
    { self.cursor += 1 }
}
@verify
func sarajevo() -> Int ensures result == 67 {
    var bursa = BosphorusReader.create()
    let edirne = bursa.view()
    bursa.advance()
    assert(bursa.position() == 1)
    return Int(edirne[0])
}
func main() -> Int { return sarajevo() }
)";
    for (unsigned variant : {0u, 1u, 2u}) {
        auto program = source;
        if (variant == 1) {
            auto at = program.find("func sarajevo() -> Int ensures result == 67");
            REQUIRE(at != std::string::npos);
            program.replace(at, std::string("func sarajevo() -> Int ensures result == 67").size(),
                            "func sarajevo() -> Int ensures result == 68");
        } else if (variant == 2) {
            auto at = program.find("requires self.cursor < 67");
            REQUIRE(at != std::string::npos);
            program.replace(at, std::string("requires self.cursor < 67").size(),
                            "requires self.cursor <= 67");
        }
        CompileOptions options;
        options.load_module = collection_test::library;
        auto c = compile_for_host({{"bosphorus.yugo", program}}, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        VerificationOptions verify_options;
        verify_options.solver = YUGO_TEST_Z3;
        verify_options.only = {"Main.sarajevo"};
        const auto& report = verify(*c, verify_options);
        INFO(verification_json(report, c->sources));
        CHECK(report.ok() == (variant == 0));
    }
}
#endif
