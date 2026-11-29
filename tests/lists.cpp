#include "collection_support.h"
#include "object_audit.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include <catch2/catch_test_macros.hpp>
#include <sstream>

using namespace yugo;

namespace {
std::unique_ptr<Compilation> built(std::string source, std::string triple = "arm64-none") {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.target.triple = std::move(triple);
    return compile({{"kotor.yugo", std::move(source)}}, options);
}
const Diagnostic* first_error(const Compilation& c) {
    for (const auto& d : c.diagnostics.all()) {
        if (d.severity == Severity::Error) {
            return &d;
        }
    }
    return nullptr;
}
#ifdef YUGO_HAS_LLVM
std::string emitted(Compilation& c, OutputKind kind, unsigned optimization) {
    auto output = emit_llvm(c.module, c.sources, c.diagnostics, {kind, optimization, true});
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(output.success);
    return output.bytes;
}
std::vector<std::string> instructions(const std::string& assembly, const std::string& symbol) {
    std::vector<std::string> result;
    std::istringstream lines(assembly);
    std::string line;
    bool inside = false;
    while (std::getline(lines, line)) {
        if (line == symbol + ":") {
            inside = true;
            continue;
        }
        if (!inside) {
            continue;
        }
        if (line.starts_with(".Lfunc_end") ||
            (!line.empty() && !std::isspace(static_cast<unsigned char>(line[0])) &&
             line.back() == ':' && line[0] != 'L' && line[0] != '.')) {
            break;
        }
        auto first = line.find_first_not_of(" \t");
        if (first == std::string::npos || line[first] == '.' || line[first] == '/' ||
            !std::isspace(static_cast<unsigned char>(line[0]))) {
            continue;
        }
        result.push_back(line.substr(first));
    }
    return result;
}
#endif

const std::string kotor_timer = R"(import bare
immovable struct KotorTimer: bare.Linked {
    var deadline: u64
    var link: bare.Link
}
)";
}

TEST_CASE("list elements hold exactly one link", "[lists][diagnostics]") {
    struct Case {
        std::string declaration;
    };
    for (const auto& ohrid :
         {Case{"immovable struct KotorTimer: bare.Linked { var deadline: u64 }"},
          Case{"immovable struct KotorTimer: bare.Linked { var a: bare.Link\n    var b: bare.Link "
               "}"}}) {
        CAPTURE(ohrid.declaration);
        auto c =
            built("import bare\n" + ohrid.declaration +
                  "\nfunc kotor_count() -> Int {\n    let list = bare.List<KotorTimer>.empty()\n"
                  "    return list.count()\n}\n");
        INFO(c->diagnostics.render_text(c->sources));
        auto error = first_error(*c);
        REQUIRE(error);
        CHECK(error->code == "E0354");
        CHECK(error->message == "a bare.List element has exactly one bare.Link field");
        REQUIRE(!error->labels.empty());
        CHECK(error->labels[0].message == "requested by this staged instantiation");
        CHECK(c->sources.file(error->labels[0].span.file).name.ends_with("bare/list.yugo"));
        bool user = false;
        for (const auto& label : error->labels) {
            user |= c->sources.file(label.span.file).name == "kotor.yugo";
        }
        CHECK(user);
    }
    auto plain = built("import bare\nfunc kotor_count() -> Int {\n"
                       "    let list = bare.List<Int>.empty()\n    return list.count()\n}\n");
    REQUIRE(first_error(*plain));
    CHECK(first_error(*plain)->code == "E0250");
    CHECK(first_error(*plain)->message == "'i64' does not satisfy protocol 'bare.Linked'");
}

TEST_CASE("unowned linking states a contract", "[lists][diagnostics]") {
    for (auto call : {"list.push_back(&kotor_a)", "list.push_front(&kotor_a)",
                      "list.remove(&kotor_a)", "list.insert_after(&kotor_a, &kotor_a)"}) {
        CAPTURE(call);
        auto c = built(kotor_timer +
                       "func kotor_link(_ list: inout bare.List<KotorTimer>, _ "
                       "kotor_a: inout KotorTimer) {\n    " +
                       call + "\n}\n");
        auto error = first_error(*c);
        REQUIRE(error);
        CHECK(error->code == "E0210");
    }
    auto safe = built(kotor_timer + R"(struct KotorHeap: bare.Heap {
    typealias Flags = ()
    safe static func allocate(size: UInt, alignment: UInt, flags: ()) -> *mut u8 { return nil }
    unsafe static func deallocate(_ pointer: *mut u8, size: UInt, alignment: UInt) {}
}
func kotor_read(_ list: inout bare.List<KotorTimer>, _ owned: inout bare.OwnedList<KotorTimer, KotorHeap>) -> Int {
    _ = list.pop_front()
    _ = owned.pop_front()
    return list.count() + owned.count()
}
)");
    INFO(safe->diagnostics.render_text(safe->sources));
    CHECK(safe->ok());
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("linking compiles to pointer updates", "[lists][codegen]") {
    auto c = built(kotor_timer + R"(import raw
@export("C", name: "kotor_push")
func kotor_push(_ list: *mut bare.List<KotorTimer>, _ timer: *mut KotorTimer) {
    unsafe { list.pointee.push_back(timer) }
}
@export("C", name: "kotor_pop")
func kotor_pop(_ list: *mut bare.List<KotorTimer>) -> *mut KotorTimer {
    unsafe {
        switch list.pointee.pop_front() {
            case .some(let timer): return timer
            case .none: return nil
        }
    }
}
@export("C", name: "yugo_env_trap")
unsafe func kotor_trap(_ site: *raw.TrapSite, _ a: u64, _ b: u64) -> Never { while true {} }
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto assembly = emitted(*c, OutputKind::Assembly, 2);
    for (auto symbol : {"kotor_push", "kotor_pop"}) {
        CAPTURE(symbol);
        auto code = instructions(assembly, symbol);
        INFO(assembly.substr(assembly.find(std::string(symbol) + ":"), 600));
        REQUIRE(!code.empty());
        for (const auto& instruction : code) {
            CHECK((!instruction.starts_with("bl") || instruction == "bl\tyugo_env_trap"));
        }
        CHECK(code.size() < 64);
    }
    auto object = emitted(*c, OutputKind::Object, 0);
    CHECK(object_audit::undefined_symbols(object).empty());
}
#endif
