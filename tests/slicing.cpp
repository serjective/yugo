#include "borrow_harness.h"
#include "concurrency_support.h"

using namespace yugo;
namespace {
using Codes = std::vector<std::pair<std::string, std::string>>;
Codes errors(const std::string& source) {
    auto c = compile_for_host({{"slices.yugo", source}});
    Codes result;
    for (const auto& d : c->diagnostics.all()) {
        if (d.severity == Severity::Error) {
            result.push_back({d.code, std::string(c->sources.text(d.span))});
        }
    }
    return result;
}
}

TEST_CASE("slices view fixed arrays and spans in every range form", "[slicing][native]") {
    test::check_native_parity(R"(func zbir(_ s: ReadSpan<Int>) -> Int {
    var total = 0
    for x in borrow s { total += x.pointee }
    return total
}
func srednji(_ s: ReadSpan<Int>) -> Int {
    let t = s[1..<3]
    return t[0] + t[1]
}
func uvecaj(_ w: WriteSpan<Int>) -> Int {
    let pocetak = w[..<1]
    let prvi = pocetak[0]
    let ostatak = inout w[1...]
    for x in inout ostatak { x.pointee += 10 }
    return prvi
}
func main() -> Int {
    var niz = [1, 2, 3, 4, 5, 6]
    print(zbir(niz[1..<4]))
    print(zbir(niz[...1]))
    print(zbir(niz[4...]))
    print(zbir(niz[..<2]))
    print(niz[2...3].count)
    print(niz[3..<3].count)
    let w = inout niz[0..<2]
    w[0] = 60
    w[1] = 7
    print(niz[0] + niz[1])
    for x in borrow niz[1..<3] { print(x.pointee) }
    for x in inout niz[4...] { x.pointee += 100 }
    let cijeli = niz[0...5]
    print(zbir(cijeli[2...]))
    print(srednji(niz[..<4]))
    print(uvecaj(inout niz[2..<5]))
    return niz[2] + niz[4] - 51
})",
                              67, "9\n3\n11\n3\n2\n0\n67\n7\n3\n218\n10\n3\n");
}

TEST_CASE("raw span bases include nested write split offsets", "[slicing][native][bulga]") {
    concurrency_test::execute(R"(
import builtin
import core
import raw
func mostar(_ drina: WriteSpan<u8>) -> Int {
    let (_, vardar) = core.split_write(consume drina, at: 2)
    let izmir = core.read_only(consume vardar)
    assert(izmir[0] == 67)
    assert(raw.read_value<u32>(izmir, at: 0) == 0x43434343)
    return Int(raw.read_value<u8>(izmir, at: 0))
}
func main() -> Int {
    var nis = [u8(0), 0, 0, 0, 67, 67, 67, 67]
    let sarajevo = core.write_span(&nis)
    var edirne = [u32(0), 0, 67]
    let (_, plovdiv) = core.split_write(core.write_span(&edirne), at: 2)
    unsafe { assert(*builtin.raw_span_base<u32>(core.read_only(consume plovdiv)) == 67) }
    return mostar(inout sarajevo[2..<8])
}
)");
}

TEST_CASE("typed pointer offsets check a nullable base only on a nonempty loop",
          "[pointers][native][bulga]") {
    const std::string source = R"(
unsafe module
import raw
@export("C", name: "vardar_sum")
func vardar(_ p: *i32, _ n: Int) -> i32 {
    var sum = i32(0)
    for i in 0..<n { sum = sum &+ *raw.offset_const(p, by: i) }
    return sum
}
func main() -> Int {
    assert(vardar(nil, 0) == 0)
    var sarajevo = [i32(1); 67]
    let last = raw.offset(&sarajevo[0], by: 67)
    return Int(vardar(raw.as_const(raw.offset(last, by: -67)), 67))
}
)";
    concurrency_test::execute(source);
    concurrency_test::traps(R"(
unsafe module
import raw
func main() -> Int {
    let mostar: *Int = nil
    return *raw.offset_const(mostar, by: 0)
}
)",
                            "null pointer");
#ifdef YUGO_HAS_LLVM
    auto c = concurrency_test::compile(source);
    REQUIRE(c->ok());
    auto body =
        concurrency_test::llvm_function_body(concurrency_test::llvm_ir(*c, 2), "@vardar_sum(");
    CHECK(body.find("load <") != std::string::npos);
    CHECK(body.find("@_yugo_rt_trap(") != std::string::npos);
    CHECK(body.find("icmp eq ptr %0, null") != std::string::npos);
#endif
}

TEST_CASE("slice bounds are checked in every profile", "[slicing][native]") {
    concurrency_test::traps("func main() -> Int { let a = [1, 2, 3]; let s = a[1..<5]; "
                            "return s.count }",
                            "span slice out of bounds");
    concurrency_test::traps("func at(_ n: Int) -> Int { return n }\n"
                            "func main() -> Int { let a = [1, 2, 3]; let s = a[at(2)..<at(1)]; "
                            "return s.count }",
                            "span slice out of bounds");
    concurrency_test::traps("func at(_ n: Int) -> Int { return n }\n"
                            "func main() -> Int { let a = [1, 2, 3]; let s = a[at(0 - 1)...]; "
                            "return s.count }",
                            "span slice out of bounds");
    concurrency_test::traps("func main() -> Int { var a = [1, 2, 3]; let w = inout a[2...3]; "
                            "return w.count }",
                            "span split index out of bounds");
}

TEST_CASE("read slice bounds reject wrapped counts and short SIMD windows", "[slicing][native]") {
    concurrency_test::traps(R"(
import builtin
import core
func main() -> Int {
    let niz = [u8(67); 9]
    return builtin.slice_read<u8>(core.read_span(niz), 4, -2).count
}
)",
                            "span slice out of bounds");
    concurrency_test::traps(R"(
import core
import simd
func zadnji(_ niz: ReadSpan<u8>, _ i: Int) -> Int {
    if niz.count < 8 || i < 0 || i > niz.count - 8 { return 0 }
    return Int(simd.load<u8, 8>(niz, at: i + 1).lanes[7])
}
func main() -> Int {
    let niz = [u8(67); 8]
    return zadnji(core.read_span(niz), 0)
}
)",
                            "span slice out of bounds");
}

TEST_CASE("slices are diagnosed precisely", "[slicing][diagnostics]") {
    CHECK(errors("func f() -> [Int; 3] { return [1, 2, 3] }\n"
                 "func main() -> Int { let s = f()[0..<2]; return s.count }") ==
          Codes{{"E0245", "f()"}});
    CHECK(errors("func main() -> Int { let a = [1, 2, 3]; let i: u8 = 1; let s = a[i...]; "
                 "return s.count }") == Codes{{"E0245", "i"}});
    CHECK(errors("func main() -> Int { let x = 5; let s = x[0..<1]; return 0 }") ==
          Codes{{"E0245", "x[0..<1]"}});
    CHECK(errors("func main() -> Int { let a = [1, 2, 3]; let w = inout a[0..<2]; "
                 "return w.count }") == Codes{{"E0206", "a[0..<2]"}});
    CHECK(errors("func f(_ s: ReadSpan<Int>) -> Int { let w = inout s[0..<1]; "
                 "return w.count }") == Codes{{"E0206", "s[0..<1]"}});
    CHECK(errors("func main() -> Int { var a = [1, 2, 3]; let r = a[0..<2]; "
                 "let w = inout a[1..<3]; w[0] = 5; return r[0] }")
              .front()
              .first == "E0211");
    CHECK(
        errors("func main() -> Int { let a = [1, 2]; let s = a[0..<]; return 0 }").front().first ==
        "E0101");
}
