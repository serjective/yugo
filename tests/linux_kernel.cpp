#include "collection_support.h"
#include "object_audit.h"
#include "yugo/backend.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/support.h"
#include <catch2/catch_test_macros.hpp>
#include <regex>
#include <set>
#include <sstream>

using namespace yugo;

namespace {
std::unique_ptr<Compilation> kernel_build(const std::string& source, std::string_view features = {},
                                          std::vector<SourceInput> extra = {}) {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.target.triple = "arm64-linux-kernel";
    options.target.cpu_feature_request = std::string(features);
    extra.insert(extra.begin(), {"kotor-kernel.yugo", source});
    return compile(std::move(extra), options);
}
bool contains(std::string_view text, std::string_view part) {
    return text.find(part) != std::string_view::npos;
}
std::vector<const Diagnostic*> coded(const Compilation& c, std::string_view code) {
    std::vector<const Diagnostic*> result;
    for (const auto& d : c.diagnostics.all()) {
        if (d.code == code) {
            result.push_back(&d);
        }
    }
    return result;
}
#ifdef YUGO_HAS_LLVM
struct Driven {
    int exit;
    std::string err;
};
Driven drive(std::vector<std::string> arguments) {
    std::ostringstream out, err;
    int exit = run_driver(arguments, out, err);
    return {exit, err.str()};
}
#endif
}

TEST_CASE("the Linux kernel environment compiles for the Linux triple", "[linux-kernel]") {
    struct Case {
        std::string_view request, canonical, llvm;
        Architecture architecture;
    };
    for (const auto& kotor : {Case{"arm64-linux-kernel", "aarch64-unknown-linux-kernel",
                                   "aarch64-unknown-linux-gnu", Architecture::Arm64},
                              Case{"aarch64-unknown-linux-kernel", "aarch64-unknown-linux-kernel",
                                   "aarch64-unknown-linux-gnu", Architecture::Arm64},
                              Case{"riscv64-linux-kernel", "riscv64-unknown-linux-kernel",
                                   "riscv64-unknown-linux-gnu", Architecture::RiscV64}}) {
        CAPTURE(kotor.request);
        TargetInfo target;
        target.triple = std::string(kotor.request);
        REQUIRE(resolve_target(target).empty());
        CHECK(target.triple == kotor.canonical);
        CHECK(target_llvm_triple(target) == kotor.llvm);
        CHECK(target.architecture == kotor.architecture);
        CHECK(target.os == OperatingSystem::None);
        CHECK_FALSE(target.has_runtime());
        CHECK_FALSE(target.uses_libc());
        CHECK_FALSE(target_is_host(target));
        CHECK(target_reserves_platform_register(target) ==
              (kotor.architecture == Architecture::Arm64));
    }
    TargetInfo unknown;
    unknown.triple = "arm64-kernel";
    CHECK(contains(resolve_target(unknown), "-linux-kernel (linux-kernel)"));
    auto c = kernel_build(R"(import target
@export("C", name: "kotor_value")
func kotor_value() -> Int {
    const if !target.is_linux_kernel || target.is_bare_metal || target.has_runtime {
        #error("exactly the linux-kernel environment")
    }
    return 67
}
)",
                          {}, {{"sistem.linux.yugo", "import Missing\n%%%"}});
    INFO(c->diagnostics.render_text(c->sources));
    CHECK(c->ok());
}

TEST_CASE("the kernel's defaults come from its environment row", "[linux-kernel]") {
    const auto& row = environment_info(Environment::LinuxKernel);
    CHECK(row.name == "linux-kernel");
    CHECK_FALSE(row.trap_text);
    CHECK(row.frame_limit == 2048);
    CHECK_FALSE(row.simd);
    for (auto features : {"+simd", "+dotprod"}) {
        CAPTURE(features);
        auto refused = kernel_build("@export(\"C\") func kotor() -> Int { return 67 }\n", features);
        REQUIRE(refused->diagnostics.all().size() == 1);
        CHECK(refused->diagnostics.all()[0].code == "E0842");
        CHECK(refused->diagnostics.all()[0].message ==
              "a linux-kernel build cannot use FP/SIMD registers (simd, or a CPU feature that "
              "needs them): kernel code does not save them");
    }
    auto fp = kernel_build("@export(\"C\", name: \"kotor\")\n"
                           "func kotor(_ x: Int) -> Int { let f: f64 = 1.5; return Int(f) + x }\n");
    auto reports = coded(*fp, "E0841");
    REQUIRE(!reports.empty());
    CHECK(contains(reports[0]->message, "which this linux-kernel build does not use"));
    CHECK(reports[0]->notes.back() ==
          "use integer or fixed-point arithmetic: kernel code does not save FP/SIMD registers");
    auto runtime = kernel_build("import core\n@export(\"C\", name: \"kotor\")\n"
                                "func kotor() -> Int { return core.shared<Int>(67).pointee }\n");
    REQUIRE(!coded(*runtime, "E0840").empty());
    CHECK(
        contains(coded(*runtime, "E0840")[0]->message, "which a linux-kernel build does not have"));
    auto global =
        kernel_build("@extern(\"C\") unsafe func kotor_read() -> Int\n"
                     "let ohrid: Int = read()\n"
                     "func read() -> Int { unsafe { return kotor_read() } }\n"
                     "@export(\"C\", name: \"kotor\") func kotor() -> Int { return ohrid }\n");
    REQUIRE(!coded(*global, "E0843").empty());
    CHECK(contains(coded(*global, "E0843")[0]->message, "which a linux-kernel build needs"));
#ifdef YUGO_HAS_LLVM
    auto traps = kernel_build("@export(\"C\", name: \"kotor_add\")\n"
                              "func kotor_add(_ a: Int, _ b: Int) -> Int { return a + b }\n");
    REQUIRE(traps->ok());
    auto ir =
        emit_llvm(traps->module, traps->sources, traps->diagnostics, {OutputKind::LLVM, 0, true});
    REQUIRE(ir.success);
    CHECK(contains(ir.bytes, "kotor-kernel.yugo\\00\""));
    CHECK_FALSE(contains(ir.bytes, "c\"integer overflow\\00\""));
    TempDirectory sarajevo;
    auto source = sarajevo.path() / "kotor.yugo";
    std::string error;
    REQUIRE(write_file(source, R"(unsafe module
func zadrzi(_ p: *mut u8) { asm("// {p}", p: in p) }
@export("C", name: "kotor_big")
func kotor_big() -> Int {
    var scratch: [u8; 4096] = [0; 4096]
    zadrzi(&scratch[0])
    return Int(scratch[67])
}
)",
                       error));
    auto object = (sarajevo.path() / "kotor.o").string();
    auto limited = drive({"--target=arm64-linux-kernel", "-c", source.string(), "-o", object});
    INFO(limited.err);
    CHECK(limited.exit == 0);
    CHECK(contains(limited.err, "warning[W0008]"));
    CHECK(contains(limited.err, "over the 2048-byte limit"));
    auto unlimited = drive(
        {"--target=arm64-linux-kernel", "--max-frame=0", "-c", source.string(), "-o", object});
    CHECK(unlimited.exit == 0);
    CHECK_FALSE(contains(unlimited.err, "W0008"));
#endif
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("kernel objects suit the module loader", "[linux-kernel][native]") {
    auto c = kernel_build(R"(import bare
import core
struct KotorHeap: bare.Heap {
    typealias Flags = ()
    safe static func allocate(size: UInt, alignment: UInt, flags: ()) -> *mut u8 { return nil }
    unsafe static func deallocate(_ pointer: *mut u8, size: UInt, alignment: UInt) {}
}
@export("C", name: "kotor_entry")
func kotor_entry(_ seed: Int) -> Int {
    let table: [Int; 4] = [60, 7, seed, 0]
    switch bare.Box<Int, KotorHeap>.try_new(seed, flags: ()) {
    case .ok(let boxed): return table[0] + table[1] + boxed.get().pointee - seed
    case .err(_): return table[0] + table[1]
    }
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    const std::set<std::string> allowed{"yugo_env_trap", "memcpy", "memmove", "memset"};
    for (unsigned optimization : {0u, 2u}) {
        CAPTURE(optimization);
        auto object = emit_llvm(c->module, c->sources, c->diagnostics,
                                {OutputKind::Object, optimization, true});
        REQUIRE(object.success);
        for (const auto& symbol : object_audit::undefined_symbols(object.bytes)) {
            CAPTURE(symbol);
            CHECK(allowed.contains(symbol));
        }
        auto sections = object_audit::section_names(object.bytes);
        for (auto forbidden : {".ctors", ".init_array", ".eh_frame"}) {
            CAPTURE(forbidden);
            CHECK(std::find(sections.begin(), sections.end(), forbidden) == sections.end());
        }
        // The arm64 module loader rejects GOT relocations.
        for (const auto& relocation : object_audit::relocations(object.bytes)) {
            CAPTURE(relocation.section, relocation.type);
            CHECK_FALSE(object_audit::aarch64_got_or_tls(relocation.type));
        }
        auto ir = emit_llvm(c->module, c->sources, c->diagnostics,
                            {OutputKind::LLVM, optimization, true});
        REQUIRE(ir.success);
        CHECK(contains(ir.bytes, "target triple = \"aarch64-unknown-linux-gnu\""));
        CHECK(contains(ir.bytes, "+reserve-x18"));
        CHECK(std::regex_search(ir.bytes, std::regex(R"(define dso_local [^\n]*@kotor_entry\()")));
    }
}
#endif
