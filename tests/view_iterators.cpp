#include "collection_support.h"
#include "yugo/cfg/scoped.h"

using namespace yugo;

TEST_CASE("view iterator results survive advancing moving and dropping cursors",
          "[view-iterators][iteration][borrowing]") {
    collection_test::execute(R"(
import core
func main() -> Int {
    let belgrade = [60, 7]
    var ankara = (borrow belgrade).iterator()
    let prvi = ankara.next()
    let drugi = ankara.next()
    var skopje = consume ankara
    if let visak = skopje.next() { return *visak }
    drop(skopje)
    guard let levo = prvi else { return 0 }
    guard let desno = drugi else { return 0 }
    // step() lends as next() does: a view iterator's steps outlive it too.
    var izmir = (borrow belgrade).iterator()
    let treci = izmir.step()
    let cetvrti = izmir.step()
    drop(izmir)
    guard case .some(.some(let gore)) = treci else { return 0 }
    guard case .some(.some(let dole)) = cetvrti else { return 0 }
    return *levo + *desno + *gore + *dole - 67
}
)");
}

TEST_CASE("generic view iterator contracts retain readonly opaque elements",
          "[view-iterators][generics][borrowing]") {
    collection_test::execute(R"(
import core
func nis<I: ?Owned & core.ViewIterator>(_ ankara: inout I)
    -> (I.Element?, I.Element?) from ankara {
    let prvi = ankara.next()
    let drugi = ankara.next()
    return (consume prvi, consume drugi)
}
func main() -> Int {
    let belgrade = [60, 7]
    var ankara = (borrow belgrade).iterator()
    let par = nis(&ankara)
    drop(ankara)
    guard let prvi = par.0 else { return 0 }
    guard let drugi = par.1 else { return 0 }
    return *prvi + *drugi
}
)");
}

TEST_CASE("enumerate and zip preserve view guarantees through generic adapter chains",
          "[view-iterators][iteration][generics]") {
    collection_test::execute(R"(
import core
func nis<I: ?Owned & core.ViewIterator>(_ ankara: I)
    -> ((Int, I.Element)?, (Int, I.Element)?) from ankara {
    var skopje = core.enumerate(consume ankara)
    let prvi = skopje.next()
    let drugi = skopje.next()
    drop(skopje)
    return (consume prvi, consume drugi)
}
func main() -> Int {
    let belgrade = [60, 7]
    let sarajevo = [1, 2]
    let par = nis((borrow belgrade).iterator())
    guard let prvi = par.0 else { return 0 }
    guard let drugi = par.1 else { return 0 }
    assert(prvi.0 == 0 && drugi.0 == 1 && *prvi.1 + *drugi.1 == 67)
    var ankara = core.enumerate(core.zip((borrow belgrade).iterator(),
                                       (borrow sarajevo).iterator()))
    let jedan = ankara.next()
    let dva = ankara.next()
    drop(ankara)
    guard let levo = jedan else { return 0 }
    guard let desno = dva else { return 0 }
    assert(*levo.1.1 == 1 && *desno.1.1 == 2)
    return *levo.1.0 + *desno.1.0
}
)");
}

TEST_CASE("ordinary Iterator helpers remain lending with stronger concrete arguments",
          "[view-iterators][diagnostics][generics]") {
    for (const auto& belgrade : std::vector<std::string>{
             R"(func nis<I: ?Owned & core.Iterator>(_ ankara: inout I)
                    -> (I.Element?, I.Element?) from ankara {
                    let prvi = ankara.next()
                    let drugi = ankara.next()
                    return (consume prvi, consume drugi)
                }
                func main() {})",
             R"(func nis<I: ?Owned & core.Iterator>(_ ankara: inout I)
                    -> I.Element? from ankara { return ankara.next() }
                func main() {
                    let belgrade = [67]
                    var ankara = (borrow belgrade).iterator()
                    let prvi = nis(&ankara)
                    drop(ankara)
                    if let skopje = prvi { print(*skopje) }
                })",
             R"(func main() {
                    let belgrade = [60, 7]
                    var sarajevo = [1, 2]
                    var ankara = core.zip((borrow belgrade).iterator(),
                                          (inout sarajevo).iterator())
                    let prvi = ankara.next()
                    let drugi = ankara.next()
                    if let skopje = consume prvi { print(*skopje.0) }
                    drop(drugi)
                })",
             R"(func nis<I: ?Owned & core.Iterator>(_ ankara: inout I)
                    -> (Optional<Optional<I.Element>>, Optional<Optional<I.Element>>) from ankara {
                    let prvi = ankara.step()
                    let drugi = ankara.step()
                    return (consume prvi, consume drugi)
                }
                func main() {})",
             R"(func main() {
                    var sarajevo = [1, 2]
                    var ankara = (inout sarajevo).iterator()
                    let prvi = ankara.step()
                    let drugi = ankara.step()
                    if case .some(.some(let skopje)) = consume prvi { print(*skopje) }
                    drop(drugi)
                })"}) {
        auto compilation = collection_test::compile_source("import core\n" + belgrade);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE_FALSE(compilation->ok());
        CHECK(compilation->diagnostics.all().front().code == "E0211");
    }
}

TEST_CASE("ViewIterator rejects mutable state and mutable element shapes without borrow checking",
          "[view-iterators][diagnostics]") {
    for (bool checking : {true, false}) {
        for (const auto& belgrade : std::vector<std::string>{
                 "typealias Element = Int; let izvor: MutRef<Int>; "
                 "mutating func next() -> Int? { return nil }",
                 "typealias Element = MutRef<Int>; let izvor: Ref<Int>; "
                 "mutating func next() -> MutRef<Int>? from self { return nil }"}) {
            auto compilation = collection_test::compile_source(
                "import core\nscoped struct Nis: core.ViewIterator { " + belgrade +
                    " }\nfunc main() {}",
                checking);
            INFO(compilation->diagnostics.render_text(compilation->sources));
            REQUIRE_FALSE(compilation->ok());
            CHECK(compilation->diagnostics.all().front().code == "E0251");
        }
    }
}

TEST_CASE("ViewIterator rejects own storage and unused dishonest conditional witnesses",
          "[view-iterators][diagnostics][generics]") {
    for (const auto& belgrade : std::vector<std::string>{
             R"(struct Nis: core.ViewIterator {
                    typealias Element = Ref<Int>
                    let broj: Int
                    mutating func next() -> Ref<Int>? from self {
                        return .some(borrow self.broj)
                    }
                })",
             R"(struct Nis: core.ViewIterator {
                    typealias Element = Ref<Int>
                    let broj: Unique<Int>
                    mutating func next() -> Ref<Int>? from self {
                        return .some(borrow self.broj.pointee)
                    }
                })",
             R"(struct Nis<I: ?Owned & core.Iterator>: core.Iterator {
                    typealias Element = Ref<Int>
                    let izvor: I
                    let broj: Int
                    mutating func next() -> Ref<Int>? from self {
                        return .some(borrow self.broj)
                    }
                }
                extension Nis: core.ViewIterator where I: core.ViewIterator {})",
             R"(func sarajevo<I: ?Owned & core.Iterator>(_ izvor: inout I)
                    -> I.Element? from izvor { return izvor.next() }
                struct Nis<I: ?Owned & core.Iterator>: core.Iterator {
                    typealias Element = I.Element
                    var izvor: I
                    mutating func next() -> I.Element? from self {
                        return sarajevo(&self.izvor)
                    }
                }
                extension Nis: core.ViewIterator where I: core.ViewIterator {})"}) {
        auto compilation =
            collection_test::compile_source("import core\n" + belgrade + "\nfunc main() {}");
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE_FALSE(compilation->ok());
        CHECK(compilation->diagnostics.all().front().code == "E0218");
        CHECK_FALSE(compilation->diagnostics.all().front().labels.empty());
    }
}

TEST_CASE("retained views still require the external collection lifetime",
          "[view-iterators][diagnostics][borrowing]") {
    auto compilation = collection_test::compile_source(R"(
import core
func nis() -> Ref<Int>? from () {
    let belgrade = [67]
    var ankara = (borrow belgrade).iterator()
    return ankara.next()
}
func main() {}
)");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE_FALSE(compilation->ok());
    CHECK(compilation->diagnostics.all().front().code == "E0218");
}

TEST_CASE("readonly iterator loans retain resource cleanup without borrowing cursor storage",
          "[view-iterators][ownership][borrowing]") {
    collection_test::execute(R"(
import core
var kapije: Int = 0
struct Kapija { deinit { unsafe { kapije += 1 } } }
scoped struct Nis: core.ViewIterator {
    typealias Element = Ref<Int>
    let izvor: Ref<Int>
    let kapija: Unique<Kapija>
    mutating func next() -> Ref<Int>? from self { return .some(self.izvor) }
}
struct Bursa: core.ViewIterator {
    typealias Element = Ref<Int>
    var broj: Int
    mutating func next() -> Ref<Int>? from self { self.broj += 1; return nil }
}
func skopje<I: ?Owned & core.ViewIterator>(_ ankara: inout I) -> I.Element? from ankara {
    return ankara.next()
}
func main() -> Int {
    let belgrade = 67
    var ankara = Nis(izvor: borrow belgrade, kapija: core.unique(Kapija()))
    let prvi = skopje(&ankara)
    drop(ankara)
    unsafe { assert(kapije == 1) }
    var bursa = Bursa(broj: 0)
    let prazno = bursa.next()
    drop(bursa)
    if let visak = prazno { return *visak }
    guard let rezultat = prvi else { return 0 }
    return *rezultat
}
)");
}

TEST_CASE("function values and labelled components preserve captured referent contracts",
          "[view-iterators][functions][components]") {
    collection_test::execute(R"(
import core
func nis(_ ankara: inout core.BorrowedSpanIterator<Int>,
         _ bursa: inout core.BorrowedSpanIterator<Int>) -> (Ref<Int>?, Ref<Int>?)
    from (.0: ankara, .1: bursa) {
    return (ankara.next(), bursa.next())
}
func main() -> Int {
    let belgrade = [60]
    let sarajevo = [7]
    var ankara = core.borrow_span_iterator(core.read_span(belgrade))
    var bursa = core.borrow_span_iterator(core.read_span(sarajevo))
    let skopje: (ankara: inout core.BorrowedSpanIterator<Int>,
                 bursa: inout core.BorrowedSpanIterator<Int>) -> (Ref<Int>?, Ref<Int>?) from (.0: ankara, .1: bursa) = nis
    let par = skopje(&ankara, &bursa)
    drop(ankara)
    drop(bursa)
    guard let prvi = par.0 else { return 0 }
    guard let drugi = par.1 else { return 0 }
    return *prvi + *drugi
}
)");
}

TEST_CASE("MIR rejects malformed captured referent metadata", "[view-iterators][mir]") {
    auto compilation = collection_test::compile_source(R"(
import core
func nis(_ ankara: inout core.BorrowedSpanIterator<Int>) -> Ref<Int>? from ankara {
    return ankara.next()
}
func main() {
    let belgrade = [67]
    var ankara = core.borrow_span_iterator(core.read_span(belgrade))
    let pogled = nis(&ankara)
    drop(pogled)
}
)");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    auto find_contract = [](mir::Module& module) -> cfg::BorrowContract& {
        for (auto& function : module.functions) {
            if (function.name == "Main.nis") {
                return function.borrow_contract;
            }
        }
        FAIL("missing Nis contract");
        return module.functions[module.main.value].borrow_contract;
    };
    REQUIRE(find_contract(compilation->module).referent_sources ==
            std::vector<cfg::BorrowSource>{0});
    SECTION("a referent input must be a declared source") {
        find_contract(compilation->module).referent_sources = {1};
    }
    SECTION("referent inputs must be unique") {
        find_contract(compilation->module).referent_sources = {0, 0};
    }
    SECTION("readonly state may not hide exclusive dependencies") {
        bool changed = false;
        for (uint32_t i = 1; i < compilation->module.types.size(); ++i) {
            auto id = mir::TypeId{i};
            if (compilation->module.types[id].kind == mir::TypeKind::Span) {
                std::get<mir::SpanType>(compilation->module.types[id].data).writable = true;
                changed = true;
            }
        }
        REQUIRE(changed);
    }
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(compilation->module, diagnostics));
    REQUIRE_FALSE(diagnostics.all().empty());
    CHECK(diagnostics.all().front().code == "E0901");
}

TEST_CASE("labelled results can mix retained iterator views and separate mutable inputs",
          "[view-iterators][components][borrowing]") {
    collection_test::execute(R"(
import core
func nis(_ ankara: inout core.BorrowedSpanIterator<Int>, _ bursa: MutRef<Int>)
    -> (Ref<Int>?, MutRef<Int>) from (.0: ankara, .1: bursa) {
    return (ankara.next(), consume bursa)
}
func main() -> Int {
    let belgrade = [60]
    var sarajevo = 0
    var ankara = core.borrow_span_iterator(core.read_span(belgrade))
    let par = nis(&ankara, inout sarajevo)
    drop(ankara)
    par.1.pointee = 7
    guard let prvi = par.0 else { return 0 }
    return *prvi + par.1.pointee
}
)");
}

TEST_CASE("specialized iterator function values preserve declared guarantees",
          "[view-iterators][functions][generics]") {
    collection_test::execute(R"(
import core
func nis<I: ?Owned & core.ViewIterator>(_ ankara: inout I) -> I.Element? from ankara {
    return ankara.next()
}
func main() -> Int {
    let belgrade = [60, 7]
    var ankara = core.borrow_span_iterator(core.read_span(belgrade))
    let skopje = nis<core.BorrowedSpanIterator<Int>>
    let prvi = skopje(&ankara)
    let drugi = skopje(&ankara)
    drop(ankara)
    let bursa: (inout core.RangeIterator<Int>) -> Int? = nis<core.RangeIterator<Int>>
    var sarajevo = (0..<1).iterator()
    assert((bursa(&sarajevo) ?? -1) == 0)
    guard let levo = prvi else { return 0 }
    guard let desno = drugi else { return 0 }
    return *levo + *desno
}
)");
    auto compilation = collection_test::compile_source(R"(
import core
func nis<I: ?Owned & core.Iterator>(_ ankara: inout I) -> I.Element? from ankara {
    return ankara.next()
}
func main() {
    let belgrade = [67]
    var ankara = core.borrow_span_iterator(core.read_span(belgrade))
    let skopje = nis<core.BorrowedSpanIterator<Int>>
    let prvi = skopje(&ankara)
    drop(ankara)
    if let bursa = prvi { print(*bursa) }
}
)");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE_FALSE(compilation->ok());
    CHECK(compilation->diagnostics.all().front().code == "E0211");
}

TEST_CASE("readonly associated dependencies reject contradictory same type bounds",
          "[view-iterators][associated][diagnostics]") {
    for (bool checking : {true, false}) {
        auto compilation = collection_test::compile_source(R"(
import core
func nis<I: ?Owned & core.ViewIterator>(_ ankara: inout I) -> I.Element? from ankara
    where I.Element == MutRef<Int> { return ankara.next() }
func main() {}
)",
                                                           checking);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE_FALSE(compilation->ok());
        CHECK(compilation->diagnostics.all().front().code == "E0254");
    }
}
