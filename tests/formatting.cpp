#include "concurrency_support.h"
#include "yugo/cfg/scalar.h"
#include "yugo/float_text.h"
#include "yugo/system_host.h"
#include <catch2/catch_test_macros.hpp>
#include <charconv>
#include <cmath>
#include <cstring>
#include <sstream>

using namespace yugo;
using namespace yugo::concurrency_test;

namespace {
std::vector<std::pair<std::string, std::string>> errors(const std::string& source) {
    auto c = compile(source);
    std::vector<std::pair<std::string, std::string>> result;
    for (const auto& diagnostic : c->diagnostics.all()) {
        if (diagnostic.severity == Severity::Error) {
            result.emplace_back(diagnostic.code, std::string(c->sources.text(diagnostic.span)));
        }
    }
    return result;
}
uint64_t splitmix(uint64_t& state) {
    uint64_t z = (state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
size_t significant(std::string_view text) {
    auto exponent = text.find_first_of("eE");
    std::string digits;
    for (auto c : text.substr(0, exponent)) {
        if (c >= '0' && c <= '9') {
            digits += c;
        }
    }
    auto first = digits.find_first_not_of('0');
    if (first == std::string::npos) {
        return 1;
    }
    return digits.find_last_not_of('0') - first + 1;
}
std::string shortest_program(size_t count, uint64_t seed, bool single) {
    return std::string(R"(
import core
import io
func main() -> Int {
    var state: UInt = )") +
           std::to_string(seed) + R"(
    for i in 0..<)" +
           std::to_string(count) +
           R"( {
        state = state &+ 0x9E3779B97F4A7C15
        var z = state
        z = (z ^ (z >> 30)) &* 0xBF58476D1CE4E5B9
        z = (z ^ (z >> 27)) &* 0x94D049BB133111EB
        z = z ^ (z >> 31)
)" +
           (single ? "        io.print_line(\"\\(core.f32_from_bits(u32(z & 0xFFFFFFFF)))\")\n"
                   : "        io.print_line(\"\\(core.f64_from_bits(z))\")\n") +
           R"(    }
    return 67
}
)";
}
size_t check_shortest(const std::string& output, uint64_t seed, bool single) {
    std::istringstream lines(output);
    uint64_t state = seed;
    std::string line;
    size_t checked = 0;
    while (std::getline(lines, line)) {
        auto bits = splitmix(state);
        INFO(line);
        char reference[64];
        if (single) {
            uint32_t pattern = static_cast<uint32_t>(bits);
            float expected;
            std::memcpy(&expected, &pattern, 4);
            if (std::isnan(expected)) {
                CHECK(line == "nan");
            } else {
                float parsed = std::strtof(line.c_str(), nullptr);
                CHECK(std::memcmp(&parsed, &expected, 4) == 0);
                auto end = std::to_chars(reference, reference + 64, expected,
                                         std::chars_format::scientific)
                               .ptr;
                CHECK(significant(line) == significant({reference, size_t(end - reference)}));
            }
        } else {
            double expected;
            std::memcpy(&expected, &bits, 8);
            if (std::isnan(expected)) {
                CHECK(line == "nan");
            } else {
                double parsed = std::strtod(line.c_str(), nullptr);
                CHECK(std::memcmp(&parsed, &expected, 8) == 0);
                auto end = std::to_chars(reference, reference + 64, expected,
                                         std::chars_format::scientific)
                               .ptr;
                CHECK(significant(line) == significant({reference, size_t(end - reference)}));
            }
        }
        ++checked;
    }
    return checked;
}
void execute_io(const std::string& source, const Expectation& expected) {
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            auto c = compile(source, checking, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            mir::VirtualSystem system({});
            mir::InterpretOptions options;
            options.steps = 400000000;
            options.system = &system;
            auto result = mir::interpret(c->module, options);
            INFO(result.error);
            REQUIRE(result.ok());
            CHECK(result.result == expected.exit);
            CHECK(result.output == expected.output);
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                auto run = native(*c, optimization);
                INFO(run.err);
                CHECK(run.exit_code == static_cast<int>(expected.exit));
                CHECK(run.out == expected.output);
            }
#endif
        }
    }
}
}

TEST_CASE("interpolation formats segments in order into writers and strings", "[formatting]") {
    execute_io(R"yugo(
import core
import io
import text
struct Kapija { let id: Int; deinit { print(self.id) } }
func label(_ n: Int) -> Int { print(n); return n }
func main() -> Int {
    let city: StaticString = "Mostar"
    let gate = Kapija(id: 7)
    let bridge = 'b'
    print("\(city) \(gate.id)\(bridge) \(label(60) + gate.id) \(true) \(-4) \(u8(255))")
    let allocator = core.system_allocator()
    let s = text.format("[\(city)|\(core.hex(i8(-1)))|\(core.binary(u8(5)))]", allocator: allocator)
    switch s {
    case .ok(let value): print("\(value)")
    case .err(_): return 1
    }
    var out = io.stdout()
    switch io.write(&out, "Izmir \(core.padded(67, width: 5, fill: '.', alignment: .right))\n") {
    case .ok(_): {}
    case .err(_): return 2
    }
    return 67
}
)yugo",
               {67, "60\nMostar 7b 67 true -4 255\n[Mostar|ff|101]\nIzmir ...67\n7\n"});
}

TEST_CASE("interpolation borrows names, owns temporaries and stays lazy", "[formatting]") {
    execute_io(R"yugo(
import core
import io
struct Counter { var n: Int }
func main() -> Int {
    var counter = Counter(n: 60)
    counter.n += 7
    // Views and scalars make a Copyable format value; each write formats again.
    let message = "n=\(counter.n)"
    io.print_line(message)
    io.print_line(message)
    io.print_line("\(core.fixed(2.675, digits: 2)) \(core.fixed(0.125, digits: 2)) \(core.scientific(67.0, digits: 3))")
    return counter.n
}
)yugo",
               {67, "n=67\nn=67\n2.67 0.12 6.700e1\n"});
}

TEST_CASE("interpolation and closures in staged generic bodies see the instance's types",
          "[formatting][generics]") {
    execute_io(R"yugo(
import core
import io
struct Kutija<T> {
    var vrijednost: T
    func opisi() -> Int {
        let velicina = #size_of(T)
        let f = { [v = velicina] (k: Int) -> Int in
            let g = { [w = v, k = k] () -> Int in return w * 10 + k }
            return g()
        }
        io.print_line("kutija \(#type_name(T)) \(velicina)")
        return f(7)
    }
}
func sarajevo<T: core.Format & Copyable>(_ v: T) -> Int {
    let n = #size_of(T)
    let ispis = { [x = v] () -> Int in
        io.print_line("vrijednost \(x) tipa \(#type_name(T))")
        return #size_of(T)
    }
    let ime: StaticString = #type_name(T)
    let mostar = { [m = n] () -> Int in return m }
    io.print_line("\(ime) \(mostar())")
    return ispis() + n
}
func stupnjevana<T>(_ v: borrowing T) -> Int {
    let n = #size_of(T)
    let f = { [m = n] () -> Int in
        const if #size_of(T) == 8 {
            io.print_line("stupanj \(#type_name(T)) \(m)")
            return 80
        } else {
            return 10
        }
    }
    return f()
}
func main() -> Int {
    let a = Kutija(vrijednost: 67)
    let b = Kutija(vrijednost: true)
    io.print_line("\(a.opisi()) \(b.opisi())")
    io.print_line("\(sarajevo(67)) \(sarajevo(u8(7)))")
    return stupnjevana(true) + stupnjevana(67) - 23
}
)yugo",
               {67, "kutija i64 8\nkutija Bool 1\n87 17\ni64 8\nvrijednost 67 tipa i64\nu8 1\n"
                    "vrijednost 7 tipa u8\n16 2\nstupanj i64 8\n"});
}

TEST_CASE("interpolation borrows ?Owned generic parameters", "[formatting][generics]") {
    execute_io(R"yugo(
import core
import io
import text
func ohrid<N: ?Owned & core.Format>(_ n: borrowing N) -> Int {
    io.print_line("\(n)_run")
    let both = "\(n)/\(n)"
    io.print_line(both)
    return 67
}
func main() -> Int {
    let lake = switch text.string("prespa") { case .ok(let s): s; case .err(_): return 1 }
    let depth = 288
    ohrid("dojran")
    ohrid(lake)
    return ohrid("struga\(depth)")
}
)yugo",
               {67, "dojran_run\ndojran/dojran\nprespa_run\nprespa/prespa\nstruga288_run\n"
                    "struga288/struga288\n"});
}

TEST_CASE("float formatting edge cases", "[formatting][floats]") {
    execute_io(R"yugo(
import core
import io
func main() -> Int {
    io.print_line("\(0.0) \(-0.0) \(1.0) \(67.0) \(0.1) \(1e21) \(1e20) \(0.000001) \(1e-7)")
    io.print_line("\(5e-324) \(1.7976931348623157e308) \(f32(0.1)) \(f32(16777216.0))")
    io.print_line("\(core.f64_from_bits(0x7FF0000000000000)) \(core.f64_from_bits(0xFFF0000000000000))")
    return 67
}
)yugo",
               {67, "0.0 -0.0 1.0 67.0 0.1 1e21 100000000000000000000.0 0.000001 1e-7\n"
                    "5e-324 1.7976931348623157e308 0.1 16777216.0\ninf -inf\n"});
}

TEST_CASE("shortest float formatting round-trips with the host's digit count",
          "[formatting][floats]") {
#ifdef YUGO_HAS_LLVM
    for (bool single : {false, true}) {
        const uint64_t seed = single ? 6767 : 67;
        auto c = compile(shortest_program(200000, seed, single), true, Profile::Release);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto run = native(*c, 2);
        REQUIRE(run.exit_code == 67);
        CHECK(check_shortest(run.out, seed, single) == 200000);
    }
#endif
    for (bool single : {false, true}) {
        auto c = compile(shortest_program(1500, 67, single));
        REQUIRE(c->ok());
        mir::VirtualSystem system({});
        mir::InterpretOptions options;
        options.steps = 400000000;
        options.system = &system;
        auto oracle = mir::interpret(c->module, options);
        INFO(oracle.error);
        REQUIRE(oracle.ok());
        CHECK(check_shortest(oracle.output, 67, single) == 1500);
    }
}

TEST_CASE("the runtime's float text round-trips with the host's digit count",
          "[formatting][floats]") {
    for (bool single : {false, true}) {
        const uint64_t seed = single ? 6767 : 67;
        uint64_t state = seed;
        std::string output;
        for (size_t i = 0; i < 200000; ++i) {
            auto bits = splitmix(state);
            char text[64];
            auto count = single ? float_text::format(bits & 0xFFFFFFFF, float_text::Binary32, text)
                                : float_text::format(bits, float_text::Binary64, text);
            output.append(text, count);
            output += '\n';
        }
        CHECK(check_shortest(output, seed, single) == 200000);
    }
}

TEST_CASE("print writes a float exactly as interpolation formats it", "[formatting][floats]") {
    auto program = [](size_t count) {
        return R"yugo(
import core
import io
func main() -> Int {
    var state: UInt = 6767
    for _ in 0..<)yugo" +
               std::to_string(count) +
               R"yugo( {
        state = state &+ 0x9E3779B97F4A7C15
        var z = state
        z = (z ^ (z >> 30)) &* 0xBF58476D1CE4E5B9
        z = (z ^ (z >> 27)) &* 0x94D049BB133111EB
        z = z ^ (z >> 31)
        let wide = core.f64_from_bits(z)
        let single = core.f32_from_bits(u32(z & 0xFFFFFFFF))
        let half = core.f16_from_bits(u16(z & 0xFFFF))
        let brain = core.bf16_from_bits(u16((z >> 16) & 0xFFFF))
        print(wide)
        io.print_line("\(wide)")
        print(single)
        io.print_line("\(single)")
        print(half)
        io.print_line("\(half)")
        print(brain)
        io.print_line("\(brain)")
    }
    return 67
}
)yugo";
    };
    auto pairs = [](const std::string& output) {
        std::istringstream lines(output);
        std::string printed, formatted;
        size_t matched = 0;
        while (std::getline(lines, printed) && std::getline(lines, formatted)) {
            INFO(printed << " / " << formatted);
            CHECK(printed == formatted);
            matched += printed == formatted;
        }
        return matched;
    };
#ifdef YUGO_HAS_LLVM
    {
        auto c = compile(program(20000), true, Profile::Release);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto run = native(*c, 2);
        REQUIRE(run.exit_code == 67);
        CHECK(pairs(run.out) == 80000);
    }
#endif
    auto c = compile(program(500));
    REQUIRE(c->ok());
    mir::VirtualSystem system({});
    mir::InterpretOptions options;
    options.steps = 400000000;
    options.system = &system;
    auto result = mir::interpret(c->module, options);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(pairs(result.output) == 2000);
}

TEST_CASE("float parsing is correctly rounded", "[formatting][floats]") {
    const std::vector<std::string> inputs{"0",
                                          "-0.0",
                                          "1",
                                          "67",
                                          "0.1",
                                          "2.675",
                                          "1e23",
                                          "8.5e-315",
                                          "5e-324",
                                          "2e-324",
                                          "1.7976931348623157e308",
                                          "1.8e308",
                                          "4.9406564584124654e-324",
                                          "9007199254740993",
                                          "123456789012345678901234567890",
                                          "0.30000000000000004",
                                          "2.2250738585072011e-308",
                                          "2.2250738585072012e-308",
                                          "1e-400",
                                          "inf",
                                          "-inf",
                                          "3.4028235e38",
                                          "1.17549435e-38",
                                          "16777217",
                                          "7.038531e-26"};
    std::string program = "import core\nimport text\nimport io\nfunc show(_ s: StaticString) {\n"
                          "    switch text.parse_f64(text.literal(s)) {\n"
                          "    case .ok(let v): io.print_line(\"\\(core.bit_pattern(v))\")\n"
                          "    case .err(_): io.print_line(\"error\")\n    }\n"
                          "    switch text.parse_f32(text.literal(s)) {\n"
                          "    case .ok(let v): io.print_line(\"\\(core.bit_pattern32(v))\")\n"
                          "    case .err(_): io.print_line(\"error\")\n    }\n}\n"
                          "func main() -> Int {\n";
    std::string expected;
    for (const auto& input : inputs) {
        program += "    show(\"" + input + "\")\n";
        double d = std::strtod(input.c_str(), nullptr);
        float f = std::strtof(input.c_str(), nullptr);
        uint64_t db;
        uint32_t fb;
        std::memcpy(&db, &d, 8);
        std::memcpy(&fb, &f, 4);
        expected += std::to_string(db) + "\n" + std::to_string(fb) + "\n";
    }
    program += "    show(\"1.5x\")\n    show(\"\")\n    return 67\n}\n";
    expected += "error\nerror\nerror\nerror\n";
    execute_io(program, {67, expected});
}

TEST_CASE("interpolation diagnostics", "[formatting][diagnostics]") {
    using Expected = std::vector<std::pair<std::string, std::string>>;
    CHECK(errors("import core\nimport io\nstruct Kapija { let id: Int }\n"
                 "func main() { let k = Kapija(id: 67); print(\"gate \\(k)\") }") ==
          Expected{{"E0228", "k"}});
    CHECK(errors("import core\nfunc main() { print(\"\\(67)\") }") ==
          Expected{{"E0228", "\"\\(67)\""}});
    CHECK(errors("func main() { let b = b\"x\\(1)\" }").front().first == "E0104");
    CHECK(errors("import core\nimport io\nfunc main() { print(\"open \\(1\n) }").front().first ==
          "E0103");
}

TEST_CASE("the formatting example agrees in every profile and borrow mode",
          "[formatting][acceptance]") {
    std::string error;
    auto path =
        std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples" / "formatting.yugo";
    auto source = read_file(path, error);
    INFO(error);
    REQUIRE(source);
    execute_io(*source, {67, "01 Izmir-Karsiyaka: 20 min, 0.55 EUR\n"
                             "02 Kotor-Lepetane: 7 min, 4.50 EUR\n"
                             "third 0.3333333333333333, bits 0x3fd5555555555555\n"});
}

TEST_CASE("float parsing matches the host on random long decimals", "[formatting][floats]") {
    auto program = [](size_t count) {
        return std::string(R"yugo(
import core
import io
import text
func main() -> Int {
    let allocator = core.system_allocator()
    guard case .ok(var line) = text.make_mutable(capacity: 64, allocator: allocator) else { return 1 }
    var state: UInt = 6767
    for i in 0..<)yugo") +
               std::to_string(count) + R"yugo( {
        state = state &+ 0x9E3779B97F4A7C15
        var z = state
        z = (z ^ (z >> 30)) &* 0xBF58476D1CE4E5B9
        z = (z ^ (z >> 27)) &* 0x94D049BB133111EB
        z = z ^ (z >> 31)
        let digits = z % (UInt(1) << ((z >> 3) % 64))
        let exponent = Int((z >> 11) % 681) - 360
        line.clear()
        guard case .ok(_) = line.append_format("\(digits % 10000000000000000000)e\(exponent)") else { return 2 }
        guard case .ok(let wide) = text.parse_f64(line.view()) else { return 3 }
        guard case .ok(let narrow) = text.parse_f32(line.view()) else { return 4 }
        io.print_line("\(core.bit_pattern(wide)) \(core.bit_pattern32(narrow))")
    }
    return 67
}
)yugo";
    };
    auto check = [](const std::string& output, size_t count) {
        std::istringstream lines(output);
        uint64_t state = 6767;
        std::string line;
        size_t checked = 0;
        while (std::getline(lines, line)) {
            auto z = splitmix(state);
            uint64_t digits = z % (uint64_t{1} << ((z >> 3) % 64));
            int64_t exponent = static_cast<int64_t>((z >> 11) % 681) - 360;
            auto text =
                std::to_string(digits % 10000000000000000000ULL) + "e" + std::to_string(exponent);
            double wide = std::strtod(text.c_str(), nullptr);
            float narrow = std::strtof(text.c_str(), nullptr);
            uint64_t wide_bits;
            uint32_t narrow_bits;
            std::memcpy(&wide_bits, &wide, 8);
            std::memcpy(&narrow_bits, &narrow, 4);
            INFO(text);
            CHECK(line == std::to_string(wide_bits) + " " + std::to_string(narrow_bits));
            ++checked;
        }
        CHECK(checked == count);
    };
#ifdef YUGO_HAS_LLVM
    auto c = compile(program(200000), true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto run = native(*c, 2);
    REQUIRE(run.exit_code == 67);
    check(run.out, 200000);
#endif
    auto oracle = compile(program(300));
    REQUIRE(oracle->ok());
    mir::VirtualSystem system({});
    mir::InterpretOptions options;
    options.steps = 400000000;
    options.system = &system;
    auto result = mir::interpret(oracle->module, options);
    INFO(result.error);
    REQUIRE(result.ok());
    check(result.output, 300);
}

namespace {
std::pair<std::string, long> decimal_key(std::string_view text) {
    auto exponent_at = text.find_first_of("eE");
    long exponent =
        exponent_at == std::string_view::npos
            ? 0
            : std::strtol(std::string(text.substr(exponent_at + 1)).c_str(), nullptr, 10);
    std::string digits;
    long point = -1;
    for (auto c : text.substr(0, exponent_at)) {
        if (c == '.') {
            point = static_cast<long>(digits.size());
        } else if (c >= '0' && c <= '9') {
            digits += c;
        }
    }
    if (point < 0) {
        point = static_cast<long>(digits.size());
    }
    auto first = digits.find_first_not_of('0');
    if (first == std::string::npos) {
        return {"0", 0};
    }
    auto last = digits.find_last_not_of('0');
    return {digits.substr(first, last - first + 1),
            exponent + point - static_cast<long>(first) - 1};
}
// The shortest decimal that rounds back to `value` (positive, finite) in the format, the
// closest one of that length, ties to the even digit: the nearest p-digit decimal (printf
// rounds the exact value to nearest even), or its neighbour on the far side when the rounding
// interval is lopsided at a power of two.
std::pair<std::string, long> shortest_reference(double value, cfg::FloatFormat format) {
    auto rounds_back = [&](const std::string& text) {
        double parsed = 0;
        return cfg::parse_float_literal(text, format, parsed) && parsed == value;
    };
    for (int p = 1; p <= 17; ++p) {
        char nearest[64];
        snprintf(nearest, sizeof nearest, "%.*e", p - 1, value);
        if (rounds_back(nearest)) {
            return decimal_key(nearest);
        }
        std::string text = nearest;
        auto e = text.find('e');
        std::string digits;
        for (char c : text.substr(0, e)) {
            if (c != '.') {
                digits += c;
            }
        }
        long exponent = std::strtol(text.c_str() + e + 1, nullptr, 10) - (p - 1);
        auto integer = std::stoull(digits);
        integer = std::strtod(nearest, nullptr) < value ? integer + 1 : integer - 1;
        auto other = std::to_string(integer) + "e" + std::to_string(exponent);
        if (integer && significant(other) <= static_cast<size_t>(p) && rounds_back(other)) {
            return decimal_key(other);
        }
    }
    return {"", 0};
}
}

TEST_CASE("every f16 and bf16 value formats shortest and parses back",
          "[formatting][floats][f16]") {
    const char* program = R"yugo(import core
import io
import text
func readBack16(_ value: text.String, _ brain: Bool) -> UInt {
    if brain {
        switch text.parse_bf16(value.view()) {
        case .ok(let parsed): return UInt(core.bit_pattern_bf16(parsed))
        case .err(_): return 99999
        }
    }
    switch text.parse_f16(value.view()) {
    case .ok(let parsed): return UInt(core.bit_pattern_f16(parsed))
    case .err(_): return 99999
    }
}
func main() -> Int {
    for bits in 0..<65536 {
        let kotor = core.f16_from_bits(u16(bits))
        let tuzla = core.bf16_from_bits(u16(bits))
        switch text.format(kotor, allocator: core.system_allocator()) {
        case .ok(let half):
            switch text.format(tuzla, allocator: core.system_allocator()) {
            case .ok(let brain):
                io.print_line("\(half) \(readBack16(half, false)) \(brain) \(readBack16(brain, true))")
            case .err(_): return 1
            }
        case .err(_): return 1
        }
    }
    return 67
}
)yugo";
    auto check = [](const std::string& output, uint32_t step) {
        std::istringstream lines(output);
        std::string line;
        uint32_t bits = 0;
        size_t checked = 0;
        while (std::getline(lines, line)) {
            std::istringstream fields(line);
            std::string texts[2], back[2];
            fields >> texts[0] >> back[0] >> texts[1] >> back[1];
            for (int k = 0; k < 2; ++k) {
                auto format = k ? cfg::FloatFormat::BFloat16 : cfg::FloatFormat::Binary16;
                double value = cfg::widen16(uint16_t(bits), format);
                const auto& text = texts[k];
                INFO(bits << " " << k << " " << text);
                auto read = std::stoul(back[k]);
                if (std::isnan(value)) {
                    CHECK(text == "nan");
                    CHECK(std::isnan(cfg::widen16(uint16_t(read), format)));
                    continue;
                }
                CHECK(read == bits);
                if (std::isinf(value)) {
                    CHECK(text == (value > 0 ? "inf" : "-inf"));
                    continue;
                }
                bool negative = text.starts_with("-");
                CHECK(negative == std::signbit(value));
                double parsed = 0;
                auto magnitude = text.substr(negative ? 1 : 0);
                REQUIRE(cfg::parse_float_literal(magnitude, format, parsed));
                CHECK(parsed == std::fabs(value));
                if (value != 0) {
                    auto expected = shortest_reference(std::fabs(value), format);
                    CHECK(decimal_key(magnitude) == expected);
                }
                auto mantissa = magnitude.substr(0, magnitude.find('e'));
                auto point = mantissa.find('.');
                if (point != std::string::npos && mantissa.substr(point) != ".0") {
                    CHECK(mantissa.back() != '0');
                }
            }
            bits += step;
            ++checked;
        }
        return checked;
    };
#ifdef YUGO_HAS_LLVM
    auto c = compile(program, true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto run = native(*c, 2);
    REQUIRE(run.exit_code == 67);
    CHECK(check(run.out, 1) == 65536);
#endif
    std::string sampled = program;
    sampled.replace(sampled.find("for bits in 0..<65536 {"), 23,
                    "for k in 0..<255 {\n        let bits = k * 257");
    auto oracle = compile(sampled);
    INFO(oracle->diagnostics.render_text(oracle->sources));
    REQUIRE(oracle->ok());
    mir::VirtualSystem system({});
    mir::InterpretOptions options;
    options.steps = 400000000;
    options.system = &system;
    auto result = mir::interpret(oracle->module, options);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(check(result.output, 257) == 255);
}
