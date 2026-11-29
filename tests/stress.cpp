#include "hosted_compile.h"
#include "yugo/cfg/raw.h"
#include "yugo/frontend.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>
#include <charconv>
#include <cstdlib>
#include <filesystem>
#include <iostream>

using namespace yugo;
namespace {
uint32_t setting(const char* name, uint32_t fallback) {
    auto text = std::getenv(name);
    if (!text) {
        return fallback;
    }
    uint32_t value = 0;
    std::string_view input(text);
    auto [end, error] = std::from_chars(input.data(), input.data() + input.size(), value);
    REQUIRE(error == std::errc{});
    REQUIRE(end == input.data() + input.size());
    REQUIRE(value > 0);
    REQUIRE(value <= 1000000);
    return value;
}
struct Random {
    uint32_t state;
    uint32_t next() {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        return state;
    }
};
void check_span(const Compilation& c, SourceSpan span) {
    REQUIRE(span.begin <= span.end);
    REQUIRE(span.file.value <= c.sources.size());
    if (span.file) {
        REQUIRE(span.end <= c.sources.file(span.file).text.size());
    }
}
}

TEST_CASE("deterministic source stress preserves the diagnostic boundary",
          "[.stress][robustness]") {
    const std::vector<std::string> seeds = {
        R"(func belgrade(_ nis: u8 = b'\b') -> u8 {
            return switch nis { case b'0'...b'9': b'\f' default: b'\xFF' }
        }; func main() -> Int { return Int(belgrade(b'C')) })",
        "func belgrade(_ nis: Int) -> Int { return nis }; func main() -> Int { "
        "return belgrade(if true { 60 } else { 0 }) + switch 7 { case let kotor: kotor } }",
        "func belgrade<const N: Int>() -> Int where const if N > 0 { N < 100 } else { false } "
        "{ const mostar = switch N { case 0: 1 case let nis: nis }; "
        "let kotor = [67; if N > 0 { N } else { 1 }]; return kotor[0] + mostar - N }; "
        "func main() -> Int { return belgrade<7>() }",

        "const func nis<T: ConstValue>(_ mostar: borrowing T) -> T { return mostar }; "
        "func bursa<const N: Int>() -> Int where const N > 0 && N < 100 { "
        "const n = nis(67); return n }; func main() -> Int { return bursa<7>() }",
        "protocol Nis: ConstValue { const func number() -> Int }; struct Mostar: Nis { "
        "const func number() -> Int { return 67 } }; const func bursa<T: Nis>("
        "_ nis: borrowing T) -> Int { return nis.number() }; "
        "const n = bursa(Mostar()); func main() -> Int { return n }",
        "attribute Nis(_ number: Int); struct Mostar { @Nis(67) let value: Int }; "
        "func main() -> Int { let mostar = Mostar(value: 67); var n = 0; "
        "const for field in #fields(Mostar) { "
        "const if #has_attribute(field, Nis) { n += #attribute(field, Nis).number; "
        "assert(#field(mostar, field) == 67) } }; return n }",
        "func sarajevo<T, U, C: CallOnce<(T) -> U?>>(_ beograd: T, _ mostar: C) -> U? { "
        "return (consume mostar)(consume beograd) } "
        "func main() -> Int { let ankara = sarajevo(60) { [] broj in "
        "if broj == 0 { return .none }; return .some(broj + 7) }; return ankara ?? 0 }",
        "struct Nis<T> { let broj: T; var zastava: Bool } "
        "enum Mostar { case par(prvi: Int, drugi: Int); case kraj } "
        "func main() -> Int { let Nis(zastava: _, broj: (ankara, kotor)) = "
        "Nis(broj: (30, 37), zastava: true); switch Mostar.par(prvi: ankara, drugi: kotor) { "
        "case .par(drugi: let izmir, prvi: let sarajevo): return izmir + sarajevo; "
        "case .kraj: return 0 } }",
        "func main() -> Int { var nis = [30, 37]; var ankara: Int? = .some(67); "
        "(nis[0], (_, nis[1])) = (nis[1], (0, nis[0])); "
        "guard let ankara else { return 0 }; return ankara }",
        "protocol Bursa { const width: Int; const stride: Int = Self.width + 7 } "
        "struct Edirne: Bursa { const width = 60 } "
        "func ankara<L: Bursa>() -> [Int; L.stride] { return [67; L.stride] } "
        "func main() -> Int { return ankara<Edirne>()[0] }",
        "protocol Bursa { const broj: Int = 67; const par: (Int, Bool) = (Self.broj, true) } "
        "struct Edirne<T> {} extension Edirne: Bursa where T: Copyable { const broj = 67 } "
        "func main() -> Int { return Edirne<Int>.par.0 }",
        "struct Sarajevo { let broj: Int = 67; var sledeci: Unique<Sarajevo>? = nil } "
        "func main() -> Int { let nis = Sarajevo(); return nis.broj }",

        "func main() -> Int { var nis = [(60, (7, 0))]; for (sarajevo, (istanbul, _)) in "
        "inout nis { *sarajevo += *istanbul }; for var (sarajevo, (_, _)) in nis { "
        "sarajevo += 1 }; return nis[0].0 }",
        "const belgrade = 0O103; func main() -> Int { let sarajevo: [Int; 0x3] = [0B0100_0011; "
        "0o3]; return sarajevo[0b10] + belgrade - 6_7 }",
        "spec func belgrade() -> MathInt { return 0X1_0000_0000_0000_0000 + 0o103 + 0B100_0011 }",
        "func main() { let belgrade: i8 = -0x80; let sarajevo: UInt = 0XFFFF_FFFF_FFFF_FFFF; "
        "let ankara = 067; let izmir = 0o7_7_7; let mostar = 0b100_0011 }",
        "func belgrade<T, const N: Int>(_ nis: inout [T; N]) { for izmir in inout nis {} } "
        "func main() -> Int { var sarajevo = [66; 3]; for ankara in inout sarajevo { "
        "ankara.pointee += 1 }; belgrade(&sarajevo); for sofia in borrow sarajevo { "
        "assert(sofia.pointee == 67) }; return sarajevo[0] }",
        "const func belgrade(_ nis: Int) -> Int { var mostar = 0; for izmir in 0..<nis { mostar += "
        "izmir }; return mostar } const ankara = belgrade(7); func main() -> Int { return ankara }",
        "struct Sarajevo { let nis: Int; var izmir: Bool } const mostar = #fields(Sarajevo); func "
        "main() -> Int { let nis = #builder(Sarajevo); #field(nis, 0) = 67; #field(nis, 1) = true; "
        "let izmir = #finish(nis); return izmir.nis }",
        "attribute Nis(_ mostar: Int); @Nis(67) struct Sarajevo { let nis: Int } func "
        "belgrade<T>() "
        "-> Int { const if #is_struct(T) { const for izmir in 0..<#field_count(T) { "
        "print(#field_name(T, izmir)) } }; return 67 } func main() -> Int { return "
        "belgrade<Sarajevo>() }",
        "const func Sarajevo(_ nis: type, count: Int) -> type { return #array_type(nis, count) } "
        "const Mostar = Sarajevo(Int, count: 3); func main() -> Int { let nis: Mostar = [67; 3]; "
        "return nis[0] }",

        "func apply<F: CallOnce<() -> R>, R>(_ f: F) -> R { return (consume f)() }\n"
        "func main() -> Int { let f = { [n = 67] () -> Int in return n }; return apply(consume f) "
        "}",
        "func main() -> Int { var n = 60; var f = { [n = inout n] mutating () -> Void in n.pointee "
        "+= 7 }; f(); return n }",
        "func main() -> Int { let f = { [n = 67] () -> Int in return n }; let p = Ref<any Call<() "
        "-> Int>>(borrow f); return p.pointee() }",
        "func view(_ n: borrowing Int) -> Ref<Int> from n { return borrow n }\n"
        "func main() -> Int { let n = 67; let p: (n: borrowing Int) -> Ref<Int> from n = view; "
        "return p(n).pointee }",
        "protocol P { associatedtype E; func get() -> Self.E }\n"
        "struct A: P { typealias E = Int; func get() -> Int { return 67 } }\n"
        "func view<T: ?Sized>(_ x: borrowing T) -> Ref<T> from x { return borrow x }\n"
        "func main() -> Int { let a = A(); let p = Ref<any P<E = Int>>(borrow a); "
        "return view<any P<E = Int>>(p.pointee).pointee.get() }",
        "import builtin\nprotocol P { func get() -> Int }\nprotocol Q: P {}\n"
        "struct A: Q { func get() -> Int { return 67 } }\n"
        "func main() -> Int { let a = builtin.system_allocator(); "
        "switch builtin.try_unique<A>(A(), a) { case .err(let original): return 1; "
        "case .ok(let u): let p = Unique<any Q & Send>(consume u); "
        "let q = Unique<any P>(consume p); return q.pointee.get() } }",
        "unsafe func read<T: Copyable>(_ p: *T) -> T { return *p }\n"
        "unsafe func main() { var values = [60, 7]; let p = &values[0]; "
        "p[u32(1)] += 60; let same = &*p; print(same[1]); print(*p); "
        "let array = &values; (*array)[0] = 67 }",
        "protocol P { associatedtype Element; func get() -> Self.Element }\n"
        "struct Box<T: Copyable>: P { typealias Element = T; let n: T; func get() -> T { return "
        "self.n } }\n"
        "func f<C: P, U>(_ c: borrowing C) -> U where C.Element == U { return c.get() }\n"
        "func main() -> Int { let b = Box(n: 67); return f(b) }",
        "protocol P { associatedtype Element: Copyable }\n"
        "protocol Q: P where Self.Element == Int {}\n"
        "struct S: Q { typealias Element = Int }\n"
        "func f<C: Q>(_ n: C.Element) -> C.Element { return n }\n"
        "func main() -> Int { return f<S>(67) }",
        "protocol Base { func value() -> Int { return 67 } }\n"
        "protocol Child: Base, Copyable {}\nstruct S: Child {}\n"
        "func read<T: Base>(_ x: borrowing T) -> Int { return x.value() }\n"
        "func main() -> Int { let s = S(); return read(s) }",
        "func count<T, const N: Int>(_ a: borrowing [T; N]) -> Int { return N }\n"
        "struct Box<T> { let value: T }\nfunc main() { let values = [60, 7]; "
        "let box = Box(value: count<_, 2>(values)); print(box.value) }",
        "enum Choice<T> { case some(T); case none }\n"
        "func main() { let result = Result<_, Int>.ok(67); let choice = Choice.some(7) }",
        "func main() { let n = 67; let value = Optional.some(borrow n); "
        "switch value { case .some(let view): print(view.pointee); case .none: return } }",
        "let answer: Int = identity<Int>(67)\n"
        "func identity<T>(_ x: T) -> T { return consume x }\n"
        "func main() -> Int { return answer }",
        "var counter: Int = 60\nfunc main() -> Int { unsafe { counter += 7; return counter } }",
        "struct Pair { var a: Int; var b: Int }\nvar pair: Pair = Pair(a: 60, b: 7)\n"
        "func main() { unsafe { let r = borrow pair.a; pair.b = 67; print(r.pointee) } }",
        "let flag: Bool = false && later\nlet later: Bool = true\n"
        "func main() { assert(!flag) }",
        R"(func main() { let chars: [Char; 3] = ['C', '😀', '\u{10FFFF}'];
            print(Char(u32(chars[1]))); print(chars[0] < chars[2]) })",
        R"(import builtin
func main() { let data = b"\xFF\x00\x43"; print(builtin.raw_bytes_count(data)) })",
        "import builtin\nfunc main() -> Int { let values = [60, 7]; "
        "let view = builtin.read_span<Int, 2>(values); "
        "let tail = builtin.slice_read<Int>(view, 1, 1); return tail[0] }",
        "func identity<T>(_ x: T) -> T { return consume x }\n"
        "unsafe func main() { var x = 67; var p: *mut Int = &x; "
        "let nested: *mut *mut Int = &p; let alias = identity<*mut Int>(nested.pointee); "
        "let tuple: (*mut Int,) = (alias,); print(tuple.0.pointee) }",
        "func f(_ x: Int) -> Int { return x }\n"
        "unsafe func main() { let callback: ((Int) -> Int) = f; "
        "let pointer: *((Int) -> Int) = &callback; let optional: (*Int)? = .none; "
        "let number: Int? = .some(67); let p: *Int? = &number; print(pointer.pointee(67)) }",
        "unsafe module\nimport builtin\nfunc main() { var slot = builtin.raw_uninit<Int>(); "
        "let p = builtin.raw_uninit_pointer<Int>(&slot); builtin.raw_initialize<Int>(p, 67); "
        "let value = builtin.raw_assume_init<Int>(consume slot); defer { print(value) } }",
        "@repr(\"C\") union U { var i: Int; var f: f64 }\n"
        "unsafe func main() { let u = U(i: 67); let p = &u.i; print(p.pointee) }",
        "import builtin\nfunc f<T: BitwiseCopyable>(_ x: T) { "
        "let m = builtin.raw_manual<T>(consume x); defer { builtin.raw_manual_destroy<T>(consume "
        "m) } "
        "}",

        "scoped struct V { let refs: [Ref<Int>; 2] } "
        "func both(_ x: borrowing Int, _ y: borrowing Int) -> V from (x, y) { "
        "return V(refs: [borrow x, borrow y]) } "
        "func main() { var x = 60; let y = 7; let v = both(x, y); "
        "var r = v.refs[0]; r = borrow y; print(r.pointee) }",
        "func f(_ i: Int, _ j: Int) { var a = [60, 7]; if !(i == j) { "
        "let x = inout a[i]; let y = inout a[j]; x.pointee += y.pointee } }",

        "func main() { var x = 60; let r = borrow x; print(r.pointee); x += 7; print(x) }",
        "struct R { let n: Int; deinit { print(self.n) } }\n"
        "func main() { var r = R(n: 67); let moved = consume r; r = R(n: 7); drop(moved) }",
        "func choose(_ x: Int) -> Result<Int, Int> { if x < 0 { return .err(x) }; return .ok(x) }\n"
        "func main() { switch choose(67) { case .ok(let x): print(x); case .err(let e): print(e) } "
        "}",
        "func identity<T: Copyable>(_ x: T) -> T { return x }\n"
        "func main() { let pair = (identity<Int>(67), true); print(pair.0) }",
        "struct Pair { var a: Int; var b: Int }\n"
        "func add(_ a: inout Int, _ b: inout Int) { a += b }\n"
        "func main() { var p = Pair(a: 60, b: 7); add(&p.a, &p.b); let a = [p.a, p.b]; print(a[0]) "
        "}",
        "scoped struct P { let first: Ref<Int>; let second: Ref<Int> }\n"
        "func pair(_ a: borrowing Int, _ b: borrowing Int) -> P from (first: a, second: b) { "
        "return P(first: borrow a, second: borrow b) }\n"
        "func tup(_ a: borrowing Int) -> (Ref<Int>, Ref<Int>?) from (.0: a, .1: a) { "
        "return (borrow a, .none) }\n"
        "func main() { var x = 60; let y = 7; let p = pair(x, y); x = 67; print(p.second.pointee) "
        "}",
        "func view(_ x: borrowing Int) -> Optional<Ref<Int>> from x { return .some(borrow x) }\n"
        "func main() { let x = 67; switch view(x) { case .some(let r): print(r.pointee); case "
        ".none: return } }",
        "import builtin\nfunc main() { let a = builtin.system_allocator(); "
        "switch builtin.try_shared<Int>(67, a) { case .ok(let x): print(x.pointee); case .err(let "
        "x): print(x) } }",
        "func main() { var total = 0; for i in 0..<7 { if i == 3 { continue }; total += i }; "
        "print(total) }",
        "enum E { case io(Int) from; case other }\n"
        "func read(_ x: Int) -> Result<Int, Int> { if x < 0 { return .err(x) }; return .ok(x) }\n"
        "func load() -> Result<Int, E> { let v = read(67)?; return .ok(v) }\n"
        "func main() { switch load() { case .ok(let v): print(v); case .err(_): return } }",
        "enum V { case n(Int); case p(V2, Int) }\nenum V2 { case a(Int); case b }\n"
        "func f(_ v: V, _ c: Char) -> Int { switch consume v { case .p(.a(let x), 1...9): "
        "return x; case .p(.b, _), .n(0): return 1; case .n(let k) where k > 3: return k; "
        "default: return 0 } }\n"
        "func main() { var o: Int? = .some(67); guard let x = o, x > 1 else { return }; "
        "if case .some(let y) = borrow o { print(y.pointee) }; while let z = o { print(z); "
        "o = .none }; switch (x, 'q') { case (67, 'a'...'z'): print(1); default: return } }",
        "@must_use func keep() -> Int { return 67 }\n"
        "func main() { _ = keep(); let _ = keep(); let unused = 7; keep(); return; print(1) }",
        "func main() { var n = 0; outer: for i in 0..<3 { inner: while n < 67 { n += 1; "
        "if n == 2 { continue outer }; if i == 2 { break outer }; break inner } } }",
        "func main() { print(\"\"\"\n    Sarajevo\n      Mostar \\\n    Tuzla\n    \"\"\"); "
        "print(#\"\\d+ \"quoted\" \\#t\"#); let b = b#\"\\x41\"#; print(67) }",
        "func main() -> Int { var a = [60, 7, 3, 4]; let n = a[1...].count; "
        "let w = inout a[..<1]; w[0] += 1; let k = 7; "
        "let f = { [m = k] () -> Int in return m }; return n + f() }",
        "func find(_ n: Int) -> Int? { if n > 0 { return .some(n) }; return .none }\n"
        "func main() -> Int { let a = find(0) ?? find(7) ?? 60; var b = if a > 1 { a } "
        "else if a == 0 { return 0 } else { 1 }; b = switch b { case 7: 7 default: 0 }; "
        "return a + b }",
        "const func dupli(_ x: Int, puta: Int = 2) -> Int { return x * puta }\n"
        "func zbir(_ x: Int, y: Int = 7, z: Int = dupli(30)) -> Int { return x + y + z }\n"
        "func main() -> Int { return zbir(0) + zbir(1, z: 2) + zbir(1, y: 2, z: 3) }",
        "enum Grad: i8 { case beograd = -1, istanbul, sarajevo = 10 }\n"
        "enum Slovo: Char { case a = 'a' }\n"
        "func main() -> Int { let svi = Grad.all_cases(); var n = 0; "
        "for g in borrow svi { n += Int(g.pointee.raw_value()) }; "
        "switch Grad.from_raw_value(10) { case .some(.sarajevo): return n default: return 0 } }",
        "typealias Par<T> = (T, T)\n"
        "struct Grad { enum Kvart { case centar }; struct Ulica { var broj: Int; var k: Kvart } "
        "typealias Broj = Int; func prva() -> Ulica { return Ulica(broj: 7, k: .centar) } }\n"
        "func main() -> Int { let p: Par<Grad.Broj> = (60, 7); let u = Grad().prva(); "
        "switch u.k { case Grad.Kvart.centar: return p.0 + u.broj } }",
        "enum Greska { case prazno }\n@test func sabira() { assert(60 + 7 == 67) }\n"
        "@test(traps: \"bounds\") func granice() { let a = [1]; let i = 1; print(a[i]) }\n"
        "@test(skip: \"spor\") func sporo() {}\n"
        "@test func vraca() -> Result<(), Greska> { return .ok(()) }\n"
        "func main() -> Int { return 67 }",
    };
    const std::vector<std::string> fragments = {
        "(",
        ")",
        "{",
        "}",
        "[",
        "]",
        ":",
        ";",
        ",",
        ".",
        "<",
        ">",
        "?",
        " from",
        " from (.0: ",
        "first: (",
        ".left",
        " from ()",
        "guard ",
        "\\(",
        "\"",
        "case ",
        " where ",
        "if let ",
        "yield ",
        " yields ",
        "...",
        "_",
        "_ = ",
        "@must_use ",
        "outer: ",
        "break outer",
        " ?? ",
        "if true { 1 } else { 2 }",
        "[1..<",
        "...]",
        " = 67",
        "z: 2, y: ",
        "case x = ",
        ".raw_value()",
        "struct In { struct Out {} } ",
        "typealias T = ",
        "@test ",
        "@test(traps: \"x\") ",
        "@test(skip: ",
        ": core.Buffer<Int> = [",
        "[..<",
        "\\u{",
        "\"\"\"\n",
        "#\"",
        "\"#",
        "\\#(",
        " else { return 0 }",
        "continue inner",
        "*",
        "*mut ",
        "mut",
        "->",
        "!",
        "=",
        "+",
        "\n",
        "\r\n",
        "let ",
        "var ",
        "consume ",
        "borrow ",
        "inout ",
        "any ",
        "?Sized",
        " & Send",
        "Element = Int",
        "Void",
        "Int",
        "nil",
        "return ",
        "drop",
        "unsafe ",
        "67",
        "0x_FF",
        "0b102",
        "0O8",
        "6__7",
        "67_",
        "0X",
        "b''",
        "b'",
        "b'é'",
        R"(b'\x')",
        R"(b'\xFF')",
        R"(b'\u{43}')",
        R"(b'\b'...b'\f')",
        "0",
        "-1",
        "print(67)",
        "/*",
        "*/",
        "\"",
        "é",
        std::string(1, '\xff'),
        std::string(1, '\0'),
    };
    const auto seed = setting("YUGO_STRESS_SEED", 67);
    const auto iterations = setting("YUGO_STRESS_ITERATIONS", 10000);
    Random random{seed};
    auto checkpoint = std::getenv("YUGO_STRESS_INPUT");
    for (const auto& source : seeds) {
        INFO(source);
        auto c = compile_for_host({{"seed.yugo", source}});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
    }
    for (uint32_t i = 0; i < iterations; ++i) {
        auto source = seeds[random.next() % seeds.size()];
        const auto edits = 1 + random.next() % 4;
        for (uint32_t edit = 0; edit < edits; ++edit) {
            auto at = random.next() % (source.size() + 1);
            const auto& fragment = fragments[random.next() % fragments.size()];
            switch (random.next() % 4) {
            case 0:
                source.insert(at, fragment);
                break;
            case 1:
                source.erase(at, 1 + random.next() % 12);
                break;
            case 2:
                source.replace(at, 1 + random.next() % 12, fragment);
                break;
            case 3:
                if (at < source.size()) {
                    source[at] = static_cast<char>(random.next() & 255);
                }
                break;
            }
        }
        INFO("seed " << seed << ", iteration " << i << ", input " << json_quote(source));
        if (checkpoint) {
            std::string error;
            REQUIRE(write_file(checkpoint, source, error));
        }
        CompileOptions options;
        options.max_errors = 5;
        options.borrow_check = i % 2 == 0;
        options.profile = i % 3 == 0 ? Profile::Release : Profile::Debug;
        options.recovery = i % 4 < 2 ? Recovery::Continue : Recovery::Stop;
        std::unique_ptr<Compilation> c;
        REQUIRE_NOTHROW(c = compile_for_host({{"stress.yugo", source}}, options));
        REQUIRE(c->recovery_stopped.empty());
        for (const auto& diagnostic : c->diagnostics.all()) {
            INFO(diagnostic.message);
            REQUIRE(diagnostic.code != "E0901");
            check_span(*c, diagnostic.span);
            for (const auto& label : diagnostic.labels) {
                check_span(*c, label.span);
            }
            for (const auto& fix : diagnostic.fixes) {
                check_span(*c, fix.span);
            }
        }
        REQUIRE_NOTHROW(c->diagnostics.render_text(c->sources));
        REQUIRE_NOTHROW(c->diagnostics.render_json(c->sources));
        if (i && i % 2000 == 0) {
            std::cout << "stress: seed " << seed << ", " << i << " inputs checked\n" << std::flush;
        }
    }
}

TEST_CASE("deterministic malformed MIR stress rejects invalid metadata", "[.stress][mir]") {
    auto c = compile_for_host({{"mir-stress.yugo", R"(
import builtin
protocol Bursa { const width: Int = 3; const broj: Int = 67 }
struct Edirne: Bursa {}
struct R { let n: Int; deinit { print(self.n) } }
struct Kotor { let prvi: Int; let drugi: Int }
protocol P { func value() -> Int }
protocol Q: P {}
struct A: Q { func value() -> Int { return 67 } }
let initial: Int = 0
var globalValue: Int = 67
func main() -> Int {
    var belgrade = [Edirne.broj; Edirne.width]
    let sarajevo = builtin.write_span<Int, Edirne.width>(&belgrade)
    for ankara in inout sarajevo { ankara.pointee += 1 }
    let allocator = builtin.system_allocator()
    switch builtin.storage_allocate<Int>(3, allocator) {
    case .none: return 1
    case .some(var skopje):
        let izmir = builtin.storage_append<Int>(&skopje, 67)
        let sofia = builtin.storage_pop_front<Int>(&skopje)
    }
    let a = A()
    let q = Ref<any Q>(borrow a)
    let p = Ref<any P>(q)
    assert(p.pointee.value() == 67)
    let callback = { [n = 67] () -> Int in return n }
    let erased = Ref<any Call<() -> Int>>(borrow callback)
    assert(erased.pointee() == 67)
    let once = { [n = 67] consuming () -> Int in return n }
    assert((consume once)() == 67)
    let R(n: (nis)) = R(n: 67)
    let Kotor(drugi: izmir, prvi: edirne) = Kotor(prvi: nis, drugi: 0)
    var mostar = edirne
    var kotor = izmir
    (mostar, kotor) = (kotor, mostar)
    var total = initial + mostar
    for i in 0..<7 {
        let value = R(n: i)
        if i == 3 { continue }
        total += value.n
    }
    return total
}
)"}});
    REQUIRE(c->ok());
    struct Site {
        size_t function, block, instruction;
    };
    std::vector<Site> sites;
    for (size_t f = 1; f < c->module.functions.size(); ++f) {
        const auto& function = c->module.functions[f];
        for (size_t b = 1; b < function.blocks.size(); ++b) {
            for (size_t i = 0; i < function.blocks[b].instructions.size(); ++i) {
                sites.push_back({f, b, i});
            }
        }
    }
    REQUIRE(!sites.empty());
    const auto seed = setting("YUGO_STRESS_SEED", 67);
    Random random{seed};
    const auto iterations = setting("YUGO_STRESS_ITERATIONS", 10000);
    for (uint32_t i = 0; i < iterations; ++i) {
        auto module = c->module;
        auto site = sites[random.next() % sites.size()];
        auto& function = module.functions[site.function];
        auto& block = function.blocks[site.block];
        auto& instruction = block.instructions[site.instruction];
        const auto mutation = random.next() % 30;
        INFO("seed " << seed << ", iteration " << i << ", mutation " << mutation << ", site "
                     << site.function << '/' << site.block << '/' << site.instruction);
        switch (mutation) {
        case 0:
            instruction.result = mir::LocalId{UINT32_MAX};
            break;
        case 1:
            instruction.operands.push_back(mir::LocalId{UINT32_MAX});
            break;
        case 2:
            instruction.outputs.push_back(mir::LocalId{UINT32_MAX});
            break;
        case 3:
            instruction.place.base = mir::LocalId{UINT32_MAX};
            break;
        case 4:
            instruction.callee = mir::FunctionId{UINT32_MAX};
            break;
        case 5:
            instruction.op = static_cast<mir::Op>(255);
            break;
        case 6:
            block.terminator.value = mir::LocalId{UINT32_MAX};
            break;
        case 7:
            function.locals[1].type = mir::TypeId{UINT32_MAX};
            break;
        case 8:
            module.types[mir::builtin(mir::Builtin::I64)].data = std::monostate{};
            break;
        case 10:
            instruction.element_type = {UINT32_MAX};
            break;
        case 11:
            instruction.raw = static_cast<cfg::RawOp>(UINT16_MAX);
            break;
        case 12:
            instruction.place.base = mir::GlobalId{UINT32_MAX};
            break;
        case 13:
            instruction.place.base.kind = static_cast<cfg::PlaceRoot::Kind>(67);
            break;
        case 14:
            module.globals[1].type = mir::TypeId{UINT32_MAX};
            break;
        case 15:
            module.initializer = mir::FunctionId{UINT32_MAX};
            break;
        case 16:
            module.witnesses[1].interface = mir::InterfaceId{UINT32_MAX};
            break;
        case 17:
            module.witnesses[1].methods[1] = mir::FunctionId{UINT32_MAX};
            break;
        case 18:
            module.interfaces[1].ancestors.push_back({1});
            break;
        case 19:
            module.interfaces[1].methods[0] = module.main;
            break;
        case 20:
            module.functions[module.interfaces[1].methods[1].value].dynamic_slot = {UINT32_MAX};
            break;
        case 21:
            module.witnesses[1].concrete = module.interfaces[1].type;
            break;
        case 22:
            instruction.witness = mir::WitnessId{UINT32_MAX};
            break;
        case 23:
            module.interfaces[1].bindings.push_back({"Bad", module.interfaces[1].type});
            break;
        case 24:
            module.interfaces[1].call_mode = static_cast<cfg::CallMode>(67);
            break;
        case 25:
            instruction.op = mir::Op::OwnerExtract;
            instruction.operands.clear();
            break;
        case 26:
            module.tests.push_back({"Main.kotor", mir::FunctionId{UINT32_MAX}, {}, false, {}, {}});
            break;
        case 27:
            module.tests.push_back({"", module.main, {}, true, {}, {}});
            break;
        case 28:
            function.disjoint_result = true;
            break;
        case 29: {
            instruction.tail = true;
            auto copy = instruction;
            copy.tail = false;
            block.instructions.push_back(std::move(copy));
            break;
        }
        case 9:
            block.terminator.first = mir::BlockId{UINT32_MAX};
            break;
        }
        Diagnostics diagnostics(5);
        bool accepted = true;
        REQUIRE_NOTHROW(accepted = mir::verify(module, diagnostics));
        REQUIRE_FALSE(accepted);
        REQUIRE(diagnostics.has_errors());
        CHECK(diagnostics.all()[0].code == "E0901");
        REQUIRE_NOTHROW(diagnostics.render_json(c->sources));
    }
}

namespace {
ModuleLoadResult standard_library(std::string_view name) {
    ModuleLoadResult result;
    auto root = std::filesystem::path(YUGO_TEST_STDLIB) / name;
    if (!std::filesystem::is_directory(root)) {
        result.error = "unknown standard module";
        return result;
    }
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
}
}

TEST_CASE("deterministic async and concurrency source stress", "[.stress][robustness]") {
    const std::vector<std::string> seeds = {
        "import core\nfunc main() -> Int { let nis = 0..<67; var ankara = 0; "
        "for (i, x) in nis.reversed().stride(by: 3).enumerate() { ankara += i + x }; "
        "return ankara }",
        "import core\nfunc main() -> Int { var nis = [60, 7]; var ankara = [1, 2]; "
        "for (i, (x, y)) in (inout nis).zip(inout ankara).enumerate() { *x += *y + i }; "
        "return nis[0] + nis[1] }",
        "import core\nimport task\nasync func sarajevo(_ v: borrowing [Int; 2]) -> Int {\n"
        "    await task.yield_now()\n    return v[0] + v[1]\n}\n"
        "func main() -> Int { let belgrade = [60, 7]; return task.block_on(sarajevo(belgrade)) }",
        "import core\nimport task\nasync func tick(_ n: Int) -> Int { await task.yield_now(); "
        "return n }\nasync func both() -> Int { let (a, b) = await (tick(60), tick(7)); "
        "return a + b }\nfunc main() -> Int { return task.block_on(both()) }",
        "import core\nimport task\nasync func slow(_ n: Int) -> Int { var i = 0; while i < n { "
        "await task.yield_now(); i += 1 }; return n }\nasync func race() -> Int { select {\n"
        "case let a = await slow(3): return a\ncase let b = await slow(1): return b + 66\n} }\n"
        "func main() -> Int { return task.block_on(race()) }",
        "import core\nimport task\nstruct Kars { let n: Int; deinit { print(self.n) } }\n"
        "async func edirne(_ k: Kars) -> Int { defer { print(1) }; await task.yield_now(); "
        "return k.n }\nfunc main() -> Int { let f = edirne(Kars(n: 67)); drop(f); return 67 }",
        "import core\nimport task\nasync func fib(_ n: Int) -> Int { if n < 2 { return n }; "
        "return await core.boxed(fib(n - 1)) + await core.boxed(fib(n - 2)) }\n"
        "func main() -> Int { return task.block_on(fib(10)) + 12 }",
        "import core\nimport sync\nfunc main() -> Int { let a = sync.atomic(60); "
        "a.fetch_add(7, ordering: .relaxed); return a.load(ordering: .acquiring) }",
        "import core\nfunc main() -> Int { var izmir = 60; let t = core.scoped_spawn({ "
        "[v = inout izmir] consuming () -> Int in v.pointee += 7; return 0 }); "
        "core.join_scoped(consume t); return izmir }",
        "import core\nimport task\nasync func square(_ n: Int) -> Int { return n * n }\n"
        "func main() -> Int { let pool = task.executor(threads: 1); let h = pool.spawn(square(8)); "
        "switch task.block_on(consume h) { case .some(let v): return v + 3\ncase .none: return 0 } "
        "}",
        "import core\nstruct Kars { let n: Int; deinit { print(self.n) } }\n"
        "func gates(_ v: borrowing [Int; 2]) -> yields Int { let k = Kars(n: 1); defer { "
        "print(2) }; for i in 0..<2 { yield v[i] } }\nfunc main() -> Int { let a = [60, 7]; "
        "var t = 0; for x in consume gates(a) { t += x }; var g = gates(a); "
        "while let y = g.next() { t -= y }; return t + 67 }",
    };
    const std::vector<std::string> fragments = {
        "async ",      "await ",    "select {",
        "case ",       "consume ",  "borrow ",
        "inout ",      " & Send",   "task.yield_now()",
        "(",           ")",         "{",
        "}",           ":",         ";",
        ",",           "=",         "let ",
        "var ",        "defer { ",  "return ",
        "67",          "\n",        "unsafe ",
        "core.boxed(", "?Owned & ", "drop(",
        "yield ",      " yields ",  ".next()",
    };
    const auto seed = setting("YUGO_STRESS_SEED", 67);
    const auto iterations = setting("YUGO_STRESS_ITERATIONS", 2000);
    Random random{seed};
    for (const auto& source : seeds) {
        CompileOptions options;
        options.load_module = standard_library;
        auto c = compile_for_host({{"seed.yugo", source}}, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
    }
    for (uint32_t i = 0; i < iterations; ++i) {
        auto source = seeds[random.next() % seeds.size()];
        const auto edits = 1 + random.next() % 3;
        for (uint32_t edit = 0; edit < edits; ++edit) {
            auto at = random.next() % (source.size() + 1);
            const auto& fragment = fragments[random.next() % fragments.size()];
            switch (random.next() % 3) {
            case 0:
                source.insert(at, fragment);
                break;
            case 1:
                source.erase(at, 1 + random.next() % 12);
                break;
            case 2:
                source.replace(at, 1 + random.next() % 12, fragment);
                break;
            }
        }
        INFO("seed " << seed << ", iteration " << i << ", input " << json_quote(source));
        CompileOptions options;
        options.load_module = standard_library;
        options.max_errors = 5;
        options.borrow_check = i % 2 == 0;
        options.profile = i % 3 == 0 ? Profile::Release : Profile::Debug;
        options.recovery = i % 4 < 2 ? Recovery::Continue : Recovery::Stop;
        std::unique_ptr<Compilation> c;
        REQUIRE_NOTHROW(c = compile_for_host({{"stress.yugo", source}}, options));
        REQUIRE(c->recovery_stopped.empty());
        for (const auto& diagnostic : c->diagnostics.all()) {
            INFO(diagnostic.message);
            REQUIRE(diagnostic.code != "E0901");
            check_span(*c, diagnostic.span);
            for (const auto& label : diagnostic.labels) {
                check_span(*c, label.span);
            }
            for (const auto& fix : diagnostic.fixes) {
                check_span(*c, fix.span);
            }
        }
        REQUIRE_NOTHROW(c->diagnostics.render_json(c->sources));
    }
}

TEST_CASE("deterministic malformed coroutine and atomic MIR stress", "[.stress][mir]") {
    CompileOptions options;
    options.load_module = standard_library;
    auto c = compile_for_host({{"mir-async-stress.yugo", R"(
import core
import sync
import task
struct Kars { let n: Int; deinit { print(self.n) } }
async func inner(_ n: Int) -> Int {
    await task.yield_now()
    return n
}
async func sarajevo(_ values: borrowing [Int; 3], _ guardian: Kars) -> Int {
    let kept = await inner(values[0] + guardian.n)
    await task.yield_now()
    let (a, b) = await (task.yield_now(), task.yield_now())
    select {
    case await task.yield_now():
        return kept + values[1]
    }
}
func main() -> Int {
    let counter = sync.atomic(60)
    counter.fetch_add(7, ordering: .relaxed)
    let numbers = [counter.load(ordering: .acquiring), 0, 0]
    return task.block_on(sarajevo(numbers, Kars(n: 0)))
}
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    std::vector<size_t> bodies;
    for (size_t f = 1; f < c->module.functions.size(); ++f) {
        if (c->module.functions[f].coroutine) {
            bodies.push_back(f);
        }
    }
    REQUIRE(!bodies.empty());
    const auto seed = setting("YUGO_STRESS_SEED", 67);
    Random random{seed};
    const auto iterations = setting("YUGO_STRESS_ITERATIONS", 2000);
    for (uint32_t i = 0; i < iterations; ++i) {
        auto module = c->module;
        auto& function = module.functions[bodies[random.next() % bodies.size()]];
        auto& info = *function.coroutine;
        auto& frame = module.types.coroutine(info.frame);
        std::vector<size_t> suspends;
        for (size_t b = 2; b < function.blocks.size(); ++b) {
            if (function.blocks[b].terminator.kind == mir::TermKind::Suspend) {
                suspends.push_back(b);
            }
        }
        REQUIRE(!suspends.empty());
        auto& suspend = function.blocks[suspends[random.next() % suspends.size()]].terminator;
        const auto mutation = random.next() % 10;
        INFO("seed " << seed << ", iteration " << i << ", mutation " << mutation);
        switch (mutation) {
        case 0:
            std::swap(suspend.first, suspend.second);
            break;
        case 1:
            function.blocks[suspend.first.value].terminator.kind = mir::TermKind::Cancel;
            break;
        case 2:
            info.resident.pop_back();
            frame.slots.pop_back();
            frame.flags.pop_back();
            break;
        case 3:
            frame.slots[2] = frame.slots[1];
            break;
        case 4:
            frame.flags[0] = frame.slots[1];
            break;
        case 5:
            frame.laid_out = false;
            break;
        case 6:
            function.blocks[1].terminator.kind = mir::TermKind::Jump;
            break;
        case 7:
            info.context = frame.poll;
            break;
        case 8:
            function.blocks[1].terminator.kind = mir::TermKind::Return;
            break;
        case 9:
            for (auto& any : module.functions) {
                for (auto& block : any.blocks) {
                    for (auto& in : block.instructions) {
                        if (in.op == mir::Op::CoroutinePoll) {
                            in.place.base = in.operands[0];
                        }
                    }
                }
            }
            break;
        }
        Diagnostics diagnostics(5);
        bool accepted = true;
        REQUIRE_NOTHROW(accepted = mir::verify(module, diagnostics));
        REQUIRE_FALSE(accepted);
        CHECK(diagnostics.all()[0].code == "E0901");
    }
    for (uint32_t i = 0; i < iterations; ++i) {
        auto module = c->module;
        std::vector<mir::Instruction*> atomics;
        for (auto& any : module.functions) {
            for (auto& block : any.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == mir::Op::Raw && in.operands.size() >= 2 &&
                        std::string_view(cfg::raw_contract(in.raw).name)
                            .starts_with("raw_atomic") &&
                        in.raw != cfg::RawOp::AtomicNew && in.raw != cfg::RawOp::AtomicTake &&
                        in.raw != cfg::RawOp::AtomicMutRef) {
                        atomics.push_back(&in);
                    }
                }
            }
        }
        REQUIRE(!atomics.empty());
        auto& in = *atomics[random.next() % atomics.size()];
        switch (random.next() % 3) {
        case 0:
            in.raw =
                in.raw == cfg::RawOp::AtomicLoad ? cfg::RawOp::AtomicWait : cfg::RawOp::AtomicLoad;
            break;
        case 1:
            in.operands.back() = in.operands.front();
            break;
        case 2:
            in.operands.pop_back();
            break;
        }
        Diagnostics diagnostics(5);
        bool accepted = true;
        REQUIRE_NOTHROW(accepted = mir::verify(module, diagnostics));
        REQUIRE_FALSE(accepted);
    }
}
