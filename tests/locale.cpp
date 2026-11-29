#include "debug_support.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>

TEST_CASE("locale keys retain their owner and reject escaping byte views",
          "[locale][diagnostics]") {
    using namespace yugo;
    auto belgrade = debug_test::compile(R"(
import core
import locale
import text
func ankara() -> ReadSpan<u8> from () {
    let izmir = "Belgrade"
    switch locale.root().collator().key(text.literal(izmir), max_bytes: 67, allocator: core.allocator()) {
    case .ok(let mostar): return mostar.bytes()
    case .err(_): core.panic("key failed")
    }
}
func main() {}
)");
    INFO(belgrade->diagnostics.render_text(belgrade->sources));
    REQUIRE_FALSE(belgrade->ok());
    CHECK(std::any_of(belgrade->diagnostics.all().begin(), belgrade->diagnostics.all().end(),
                      [](const Diagnostic& diagnostic) { return diagnostic.code == "E0218"; }));
}

TEST_CASE("explicit locale selection is runtime free", "[locale][diagnostics]") {
    using namespace yugo;
    CompileOptions options;
    options.target.triple = "arm64-none";
    auto ankara = debug_test::compile(R"(
import core
import locale
@export("C", name: "belgrade_locale")
func belgrade_locale() -> Int {
    for sarajevo in ["bs-Latn-BA", "bs-Cyrl-BA", "hr-HR", "sl-SI", "mk-MK",
        "sr-Cyrl-ME", "cnr", "sq-AL", "ro-RO"] {
        switch locale.named(sarajevo) {
        case .ok(_): {}
        case .err(_): return 1
        }
    }
    switch locale.named("tr") {
    case .ok(let izmir): return core.string_bytes(izmir.name()).count + 65
    case .err(_): return 1
    }
}
)",
                                      options);
    INFO(ankara->diagnostics.render_text(ankara->sources));
    CHECK(ankara->ok());
}
