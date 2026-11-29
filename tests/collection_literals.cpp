#include "concurrency_support.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
namespace {
using Codes = std::vector<std::pair<std::string, std::string>>;
Codes errors(const std::string& source) {
    auto c = concurrency_test::compile(source);
    Codes result;
    for (const auto& d : c->diagnostics.all()) {
        if (d.severity == Severity::Error) {
            result.push_back({d.code, std::string(c->sources.text(d.span))});
        }
    }
    return result;
}
} // namespace

TEST_CASE("annotated literals build heap collections in every profile",
          "[collection-literals][native]") {
    // A global is read from any thread, so its array is the thread-safe one.
    concurrency_test::execute(R"(import core
import sync
noncopyable struct Kljuc { let broj: Int }
let GLOBALNI: sync.Array<Int> = [7, 8]
func main() -> Int {
    let b: core.Buffer<u8> = [1, 2, 250]
    let a: core.Array<Int> = [10, 20, 30]
    var d: core.Deque<Int> = [5, 6]
    d.push_front(4)
    let s: core.HashSet<Int> = [1, 1, 2, 3]
    let prazno: core.Buffer<Int> = []
    let kljucevi: core.Buffer<Kljuc> = [Kljuc(broj: 60), Kljuc(broj: 7)]
    let niz = [1, 2]
    print(b.count())
    print(Int(b.at(2).pointee))
    print(a.at(1).pointee)
    print(d.count())
    print(s.count())
    print(prazno.count())
    print(GLOBALNI.at(0).pointee)
    print(niz[1])
    return kljucevi.at(0).pointee.broj + kljucevi.at(1).pointee.broj
}
)",
                              {67, "3\n250\n20\n3\n3\n0\n7\n2\n"});
}

TEST_CASE("collection literals need an annotated binding", "[collection-literals][diagnostics]") {
    CHECK(errors("import core\nfunc uzmi(_ b: core.Buffer<Int>) -> Int { return b.count() }\n"
                 "func main() -> Int { return uzmi([1, 2]) }") == Codes{{"E0245", "[1, 2]"}});
    CHECK(errors("import core\nstruct Bez {}\n"
                 "func main() -> Int { let s: core.HashSet<Bez> = [Bez()]; return 0 }") ==
          Codes{{"E0250", "Bez"}});
    CHECK(errors("import core\n"
                 "func main() -> Int { let t: core.Buffer<Int> = [1, true]; return 0 }") ==
          Codes{{"E0203", "true"}});
    CHECK(errors("import core\n"
                 "func main() -> Int { let t: core.Buffer<u8> = [1, 256]; return 0 }") ==
          Codes{{"E0204", "256"}});
}

TEST_CASE("sync.Array takes literals and explains its immutability like core.Array",
          "[collection-literals][native][diagnostics]") {
    concurrency_test::execute(R"(import core
import sync
let KAPIJE: sync.Array<Int> = [60, 7]
func saberi(_ kapije: sync.Array<Int>) -> Int {
    var zbir = 0
    for kapija in kapije { zbir += kapija }
    return zbir
}
func main() -> Int {
    let mostovi: sync.Array<Int> = [1, 2, 3]
    let radnik = core.spawn(saberi, KAPIJE)
    print(mostovi.count())
    return core.join(consume radnik)
}
)",
                              {67, "3\n"});
    auto unannotated = errors("import core\nimport sync\nfunc cuprija(_ a: sync.Array<Int>) {}\n"
                              "func main() { cuprija([1, 2]) }");
    REQUIRE(unannotated.size() == 1);
    CHECK(unannotated[0].first == "E0245");
    auto c = concurrency_test::compile("import core\nimport sync\nfunc main() {\n"
                                       "    let sahat: sync.Array<Int> = [1, 2]\n"
                                       "    sahat[0] = 67\n}");
    auto text = c->diagnostics.render_text(c->sources);
    INFO(text);
    CHECK(text.find("E0206") != std::string::npos);
    CHECK(text.find("a sync.Array is immutable; copy it into a core.Buffer with "
                    "sync.copy_to_buffer") != std::string::npos);
}
