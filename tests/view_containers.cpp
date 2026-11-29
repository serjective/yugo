#include "borrow_harness.h"
#include "collection_support.h"

using namespace yugo;
using namespace yugo::test;

namespace {
void expect(const std::string& source, BorrowExpectation expectation,
            const std::string& code = {}) {
    INFO(source);
    for (bool checking : {true, false}) {
        INFO("borrow checking: " << checking);
        auto c = collection_test::compile_source(source, checking);
        INFO(c->diagnostics.render_text(c->sources));
        bool accepted = expectation == BorrowExpectation::ValidBoth ||
                        (expectation == BorrowExpectation::BorrowViolation && !checking);
        REQUIRE(c->ok() == accepted);
        if (!accepted && !code.empty()) {
            CHECK(c->diagnostics.all()[0].code == code);
        }
    }
}
}

TEST_CASE("buffers and arrays hold Copyable read-only views", "[view-containers][native]") {
    collection_test::execute(R"(import core
func main() -> Int {
    let kotor = 60
    let budva = 7
    var refs = core.buffer<Ref<Int>>(capacity: 2)
    refs.append(borrow kotor)
    refs.append(borrow budva)
    let view = refs.span()
    return view[0].pointee + view[1].pointee
})");
    collection_test::execute(R"(import core
func main() -> Int {
    let kotor = 60
    let budva = 7
    var refs = core.buffer<Ref<Int>>(capacity: 1)
    refs.append(borrow kotor)
    refs.append(borrow budva)
    let frozen = core.freeze<Ref<Int>>(consume refs)
    let copy = frozen
    return frozen.at(0).pointee.pointee + copy.span()[1].pointee
})");
    collection_test::execute(R"(import core
func main() -> Int {
    let kotor = 60
    let budva = 7
    var refs = core.buffer<Ref<Int>>(capacity: 2)
    refs.append(borrow kotor)
    if let last = refs.pop() {
        refs.append(borrow budva)
        return last.pointee + refs.span()[0].pointee
    }
    return 0
})");
    collection_test::execute(R"(import core
import builtin
scoped struct Pair { let first: Ref<Int>; let second: Ref<Int> }
func main() -> Int {
    let a = 60
    let b = 7
    let pairs = [Pair(first: borrow a, second: borrow b), Pair(first: borrow b, second: borrow a)]
    let view = builtin.read_span<Pair, 2>(pairs)
    return view[0].first.pointee + view[1].first.pointee
})");
}

TEST_CASE("container view dependencies are checked", "[view-containers][borrowing]") {
    using E = BorrowExpectation;
    expect(R"(import core
func main() { var a = 60; var refs = core.buffer<Ref<Int>>(capacity: 1)
    refs.append(borrow a); a = 1; print(refs.span()[0].pointee) })",
           E::BorrowViolation, "E0211");
    expect(R"(import core
func add(_ refs: inout core.Buffer<Ref<Int>>) { let local = 67; refs.append(borrow local) })",
           E::BorrowViolation, "E0232");
    expect(R"(import core
func make() -> core.Buffer<Ref<Int>> from () {
    var refs = core.buffer<Ref<Int>>(capacity: 1); let x = 67; refs.append(borrow x)
    return consume refs })",
           E::BorrowViolation, "E0218");
    expect(R"(import core
func main() { let a = 60; let b = 7; var refs = core.buffer<Ref<Int>>(capacity: 2)
    refs.append(borrow a); let first = refs.at(0); refs.append(borrow b)
    print(first.pointee.pointee) })",
           E::BorrowViolation, "E0211");
    expect(R"(import core
func main() { let a = 60; var refs = core.buffer<Ref<Int>>(capacity: 1)
    refs.append(borrow a); let n = refs.count(); print(n) })",
           E::ValidBoth);
    expect("import core\nfunc f() { let refs = core.buffer<MutRef<Int>>(capacity: 1) }",
           E::MandatoryViolation, "E0250");
    expect("import core\nfunc f(_ m: core.HashMap<Int, Ref<Int>>) {}", E::MandatoryViolation,
           "E0250");
    expect("func f(_ k: Kutu<Ref<Int>>) {}", E::MandatoryViolation, "E0270");
    expect("func f(_ k: Weak<Ref<Int>>) {}", E::MandatoryViolation, "E0270");
    expect(R"(import core
func f(_ refs: borrowing core.Buffer<Ref<Int>>) { for x in borrow refs { print(x.pointee.pointee) } })",
           E::MandatoryViolation, "E0258");
    expect("struct Holder<T: ?Owned> { let item: T }", E::MandatoryViolation, "E0217");
    expect(R"(import core
func f(_ refs: core.Array<Ref<Int>>, _ key: Ref<Int>) -> Bool {
    return core.contains<core.Array<Ref<Int>>>(refs, key) })",
           E::MandatoryViolation, "E0250");
}

TEST_CASE("iterating a container of views suggests its span", "[view-containers][diagnostics]") {
    auto c = collection_test::compile_source(R"(import core
func f(_ refs: borrowing core.Buffer<Ref<Int>>) { for x in borrow refs { print(x.pointee.pointee) } })");
    REQUIRE_FALSE(c->ok());
    const auto& diagnostic = c->diagnostics.all()[0];
    CHECK(diagnostic.code == "E0258");
    REQUIRE_FALSE(diagnostic.notes.empty());
    CHECK(diagnostic.notes[0].find("span()") != std::string::npos);
}

TEST_CASE("deques hold Copyable read-only views", "[view-containers][native]") {
    collection_test::execute(R"(import core
func main() -> Int {
    let edirne = 60
    let bursa = 7
    var views = core.deque<Ref<Int>>(capacity: 1)
    views.push_back(borrow bursa)
    views.push_front(borrow edirne)
    var total = 0
    while let view = views.pop_front() { total += view.pointee }
    return total
})");
    collection_test::execute(R"(import core
func main() -> Int {
    var edirne = 60
    let bursa = 7
    var views = core.deque<Ref<Int>>(capacity: 2)
    views.push_back(borrow bursa)
    var seven = 0
    if let last = views.back() { seven = last.pointee.pointee }
    drop(views)
    edirne += seven
    return edirne
})");
}

TEST_CASE("deque view dependencies are checked", "[view-containers][borrowing]") {
    using E = BorrowExpectation;
    expect(R"(import core
func main() { var a = 60; var views = core.deque<Ref<Int>>(capacity: 1)
    views.push_back(borrow a); a = 1 })",
           E::BorrowViolation, "E0211");
    expect(R"(import core
func main() { var a = 60; var views = core.deque<Ref<Int>>(capacity: 1)
    views.push_back(borrow a); drop(views); a = 1 })",
           E::ValidBoth);
    expect(R"(import core
func main() { let a = 60; var views = core.deque<Ref<Int>>(capacity: 1)
    views.push_back(borrow a); if let view = views.pop_front() { print(view.pointee) } })",
           E::ValidBoth);
    expect("import core\nfunc f() { let d = core.deque<MutRef<Int>>(capacity: 1) }",
           E::MandatoryViolation, "E0250");
}

TEST_CASE("MIR rejects containers of exclusive views", "[view-containers][mir]") {
    auto c = collection_test::compile_source(R"(import core
func main() -> Int {
    let kotor = 67
    var refs = core.buffer<Ref<Int>>(capacity: 1)
    refs.append(borrow kotor)
    return refs.span()[0].pointee
})",
                                             false);
    REQUIRE(c->ok());
    auto exclusive = c->module.types.pointer(mir::builtin(mir::Builtin::I64), true, true);
    bool mutated = false;
    for (uint32_t i = 1; i < c->module.types.size(); ++i) {
        auto& type = c->module.types[mir::TypeId{i}];
        if (type.kind == mir::TypeKind::Owner) {
            auto& owner = std::get<mir::OwnerType>(type.data);
            if (c->module.types.scoped(owner.element)) {
                owner.element = exclusive;
                mutated = true;
            }
        }
    }
    REQUIRE(mutated);
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(c->module, diagnostics));
    REQUIRE_FALSE(diagnostics.all().empty());
    CHECK(diagnostics.all()[0].code == "E0901");
}

TEST_CASE("the views example agrees in every profile and borrow mode",
          "[view-containers][acceptance]") {
    std::string error;
    auto path = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples" / "views.yugo";
    auto source = read_file(path, error);
    INFO(error);
    REQUIRE(source);
    collection_test::execute(*source);
}

TEST_CASE("repeated insertions keep container analysis bounded", "[view-containers][borrowing]") {
    std::string source = "import core\nfunc main() -> Int { let x = 67\n"
                         "var refs = core.buffer<Ref<Int>>(capacity: 1)\n";
    for (int i = 0; i < 256; ++i) {
        source += "refs.append(borrow x)\n";
    }
    source += "return refs.span()[255].pointee }\n";
    auto c = collection_test::compile_source(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto run = mir::interpret(c->module);
    INFO(run.error);
    REQUIRE(run.ok());
    CHECK(run.result == 67);
}
