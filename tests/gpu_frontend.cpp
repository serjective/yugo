#include "gpu_support.h"
#include "yugo/device.h"
#include "yugo/mir.h"

using namespace yugo;
using gpu_test::compile_source;
using gpu_test::find;

namespace {
std::string covered(const Compilation& compilation, const Diagnostic& diagnostic) {
    return std::string(compilation.sources.text(diagnostic.span));
}
}

TEST_CASE("the bundled host render module stays retired", "[gpu][shaders][diagnostics]") {
    auto missing = compile_source("import render\nfunc main() {}");
    auto module = find(*missing, "E0240");
    REQUIRE(module);
    CHECK(module->message.find("cannot import 'render'") != std::string::npos);
}

TEST_CASE("shader declarations and their reachable helpers diagnose invalid uses",
          "[gpu][shaders][diagnostics]") {
    std::string imports = "import gpu\nimport simd\n";
    std::string varying = "struct Kotor { @position var clip: simd.Vector<f32, 4> }\n";
    std::string vertex = "@vertex func vrbas(_ t: gpu.VertexInfo) -> Kotor { "
                         "return Kotor(clip: [0.0, 0.0, 0.0, 1.0]) }\n";
    struct Case {
        std::string source, code, message;
        std::string target = "metal3.1";
    };
    const std::vector<Case> cases{
        {"@vertex " + vertex, "E0611", "marked once"},
        {"@fragment func tuzla(_ t: gpu.FragmentInfo) -> f32 { return 1.0 }", "E0611",
         "second parameter"},
        {"struct Ohrid {}\nextension Ohrid { @vertex func sivas() {} }", "E0611", "free function"},
        {vertex + "func nis(_ t: gpu.VertexInfo) { _ = vrbas(t) }", "E0602", "only in a draw"},
        {vertex + "func nis() { let zeta = vrbas }", "E0602", "no host function value"},
        {"struct Sava { @position var clip: f32 }\n"
         "@vertex func izmir(_ t: gpu.VertexInfo) -> Sava { return Sava(clip: 1.0) }",
         "E0612", "@position marks"},
        {"struct Sava { @position var clip: simd.Vector<f32, 4>\nvar level: u32 }\n"
         "@fragment func izmir(_ t: gpu.FragmentInfo, _ v: Sava) -> f32 { return 1.0 }",
         "E0612", "integer varying"},
        {"@fragment func izmir(_ t: gpu.FragmentInfo, _ v: Kotor) -> i32 { return 67 }", "E0613",
         "fragment function returns"},
        {"@fragment func izmir(_ t: gpu.FragmentInfo, _ v: Kotor, _ d: gpu.GridWrite<f32>) "
         "-> f32 { return 1.0 }",
         "E0611", "unsupported parameter"},
        {"func ankara(_ x: f32) -> f32 { return gpu.subgroup_sum(x) }\n"
         "@kernel func varna(_ t: gpu.ThreadInfo) { _ = ankara(1.0) }\n"
         "@fragment func izmir(_ t: gpu.FragmentInfo, _ v: Kotor) -> f32 { return "
         "ankara(v.clip[0]) }",
         "E0603", "subgroup operations are not available in fragment functions"},
        {"@vertex func nis(_ t: gpu.VertexInfo, _ slika: gpu.TextureRead<gpu.R32Float>) "
         "-> Kotor { return Kotor(clip: [0.0, 0.0, 0.0, 1.0]) }",
         "E0611", "fragment shader parameter"},
        {"@kernel func nis(_ t: gpu.ThreadInfo, _ slika: gpu.TextureRead<gpu.R32Float>) {}",
         "E0600", "cannot take a value"},
        {"struct Lim { var slika: gpu.TextureRead<gpu.R32Float> }\n"
         "@fragment func nis(_ t: gpu.FragmentInfo, _ v: Kotor, _ lim: Lim) -> f32 { return 1.0 }",
         "E0600", "cannot take a value"},
        {"func mostar(_ t: gpu.TextureRead<gpu.R32Float>?) -> f32 { "
         "if let slika = t { return slika.read(0, 0) }\nreturn 0.0 }\n"
         "@fragment func nis(_ t: gpu.FragmentInfo, _ v: Kotor, _ slika: "
         "gpu.TextureRead<gpu.R32Float>) "
         "-> f32 { return mostar(.some(slika)) }\n"
         "@kernel func timok(_ t: gpu.ThreadInfo) { _ = mostar(.none) }",
         "E0603", "texture operations require a fragment shader"},
        {"import builtin\nfunc main() { unsafe { _ = builtin.raw_gpu_texture_read<u64>(0,0,0) } }",
         "E0250", "requires gpu.TextureRead"},
        {vertex, "E0604", "vertex functions are not available", "sm_90"},
    };
    for (const auto& test : cases) {
        CompileOptions options;
        options.target.triple = "arm64-macos";
        options.devices.emplace_back(test.target);
        auto c = compile_source(imports + varying + test.source, options);
        INFO(c->diagnostics.render_text(c->sources));
        auto diagnostic = find(*c, test.code);
        REQUIRE(diagnostic);
        CHECK(diagnostic->message.find(test.message) != std::string::npos);
        CHECK_FALSE(covered(*c, *diagnostic).empty());
    }
}

TEST_CASE("MIR verifies shader stages, varying tables and optional color outputs",
          "[gpu][shaders][mir]") {
    auto c = compile_source(R"(import gpu
import simd
struct Kotor {
    @flat var level: u32
    @position var clip: simd.Vector<f32, 4>
}
struct Skadar { var red: f32
    var green: simd.Vector<f32, 2> }
@fragment func cetinje(_ t: gpu.FragmentInfo, _ v: Kotor, _ slika: gpu.TextureRead<gpu.R32Float>) -> Skadar? {
    if t.front_facing { return .none }
    return .some(Skadar(red: f32(v.level), green: [0.0, 1.0]))
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    REQUIRE(c->module.entries.size() == 1);
    auto& entry = c->module.entries.front();
    REQUIRE(entry.stage == cfg::EntryStage::Fragment);
    REQUIRE(entry.discards);
    REQUIRE(entry.varyings.size() == 1);
    auto reject = [&](std::string_view message) {
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(c->module, diagnostics));
        REQUIRE_FALSE(diagnostics.all().empty());
        CHECK(diagnostics.all().front().message.find(message) != std::string::npos);
    };
    SECTION("the embedded compiler reflects the texture resource") {
        REQUIRE(c->device);
        auto entries = device::reflect(c->module, *c->device);
        REQUIRE(entries.at(0).resources.size() == 1);
        const auto& texture = entries[0].resources[0];
        CHECK(texture.offset == 0);
        CHECK_FALSE(texture.writable);
        CHECK(texture.texture_format == cfg::TextureFormat::R32Float);
    }
    SECTION("texture presented as a plain value") {
        entry.parameters.at(0).kind = mir::EntryParameter::Kind::Value;
        reject("breaks its kind's contract");
    }
    SECTION("texture has a malformed resource ID") {
        auto& record = c->module.types.record(entry.parameters.at(0).device);
        record.fields.at(0).type = mir::builtin(mir::Builtin::U32);
        reject("invalid read-only texture layout");
    }
    SECTION("position and varying overlap") {
        entry.position = entry.varyings.front().field;
        reject("stage struct or color output");
    }
    SECTION("interpolated integer") {
        entry.varyings.front().interpolation = cfg::Interpolation::Perspective;
        reject("stage struct or color output");
    }
    SECTION("missing optional wrapper") {
        entry.discards = false;
        reject("result differs");
    }
    SECTION("shader presented as a kernel handle") {
        entry.reference = entry.info;
        reject("reference type");
    }
}

TEST_CASE("kernel signatures diagnose with precise ranges", "[gpu][diagnostics]") {
    struct Case {
        std::string declaration, code, message, range;
        size_t errors = 1;
    };
    std::vector<Case> cases{
        {"@kernel func kotor(_ t: gpu.ThreadInfo, _ y: WriteSpan<f32>) {}", "E0601",
         "exclusive view 'WriteSpan<f32>'", "WriteSpan<f32>"},
        {"@kernel func kotor(_ y: ReadSpan<f32>) {}", "E0600", "first parameter is gpu.ThreadInfo",
         "_ y: ReadSpan<f32>"},
        {"@kernel func kotor() {}", "E0600", "first parameter is gpu.ThreadInfo", "kotor"},
        {"@kernel func kotor(_ t: gpu.ThreadInfo) -> Int { return 67 }", "E0600", "returns nothing",
         "Int"},
        {"@kernel func kotor(_ t: gpu.ThreadInfo, _ r: Ref<Int>) {}", "E0600",
         "cannot take a value of type 'Ref<i64>'", "Ref<Int>"},
        {"@kernel func kotor(_ t: gpu.ThreadInfo, _ r: ReadSpan<Ref<Int>>) {}", "E0600",
         "elements must be plain data", "ReadSpan<Ref<Int>>"},
        {"@kernel func kotor(_ t: gpu.ThreadInfo, _ r: gpu.GridWrite<Bool>, _ s: StaticString) {}",
         "E0600", "cannot take a value of type", "StaticString"},
        {"@kernel func kotor(_ t: gpu.ThreadInfo, _ v: inout Int) {}", "E0600", "passed by value",
         "_ v: inout Int"},
        {"@kernel func kotor(_ t: gpu.ThreadInfo, _ a: gpu.AtomicSpan<i64>) {}", "E0600",
         "gpu.AtomicSpan elements are i32, u32 or f32, not 'i64'", "gpu.AtomicSpan<i64>"},
        {"@kernel func kotor(_ t: gpu.ThreadInfo, _ a: gpu.AtomicSpan<Bool>) {}", "E0600",
         "gpu.AtomicSpan elements are i32, u32 or f32, not 'Bool'", "gpu.AtomicSpan<Bool>"},
        {"@kernel func kotor(_ t: gpu.ThreadInfo, _ i: gpu.LocalIndex) {}", "E0600",
         "cannot take a value of type 'gpu.LocalIndex'", "gpu.LocalIndex"},
        {"@kernel func kotor(_ t: gpu.ThreadInfo, _ g: gpu.GroupRead<u32, 4>) {}", "E0600",
         "group memory starts in its write or atomic phase", "gpu.GroupRead<u32, 4>"},
        {"@kernel func kotor(_ t: gpu.ThreadInfo, _ g: gpu.GroupWrite<u32, 0>) {}", "E0600",
         "group memory holds at least one element", "gpu.GroupWrite<u32, 0>"},
        {"@kernel func kotor(_ t: gpu.ThreadInfo, _ g: gpu.GroupAtomics<i64, 4>) {}", "E0600",
         "gpu.GroupAtomics elements are i32, u32 or f32, not 'i64'", "gpu.GroupAtomics<i64, 4>"},
        {"@kernel func kotor<T>(_ t: gpu.ThreadInfo, _ v: ReadSpan<T>) {}\nfunc ohrid(_ k: "
         "gpu.Kernel<ReadSpan<f32>>) {}\nfunc sarajevo() { ohrid(kotor) }",
         "E0600", "generic kernel 'kotor' needs its type arguments", "kotor"},
        {"@kernel func kotor<T: BitwiseCopyable>(_ t: gpu.ThreadInfo, _ v: ReadSpan<T>) {}\n"
         "func ohrid(_ k: gpu.Kernel<ReadSpan<*mut Int>>) {}\nfunc sarajevo() { "
         "ohrid(kotor<*mut Int>) }",
         "E0600", "a kernel view's elements must be plain data, not '*mut i64'", "kotor"},
        {"@kernel(67) func kotor(_ t: gpu.ThreadInfo) {}", "E0600",
         "@kernel takes .group or .group(subgroups: N)", "67"},
        {"@kernel async func kotor(_ t: gpu.ThreadInfo) {}", "E0600", "cannot be async", "kotor"},
        {"@kernel @export(\"C\") func kotor(_ t: gpu.ThreadInfo) {}", "E0600", "C linkage", "kotor",
         2},
        {"@kernel @kernel func kotor(_ t: gpu.ThreadInfo) {}", "E0600", "marked as a kernel once",
         "kernel"},
        {"struct Mostar { @kernel func kotor(_ t: gpu.ThreadInfo) {} }", "E0600",
         "free function, not a member of 'Mostar'", "kernel"},
    };
    for (const auto& ohrid : cases) {
        INFO(ohrid.declaration);
        auto compilation = compile_source("import gpu\n" + ohrid.declaration + "\nfunc main() {}");
        INFO(compilation->diagnostics.render_text(compilation->sources));
        auto diagnostic = find(*compilation, ohrid.code);
        REQUIRE(diagnostic);
        CHECK(diagnostic->message.find(ohrid.message) != std::string::npos);
        CHECK(covered(*compilation, *diagnostic).find(ohrid.range) != std::string::npos);
        CHECK(compilation->diagnostics.error_count() == ohrid.errors);
    }
}

TEST_CASE("an exclusive kernel view suggests GridWrite in text and JSON", "[gpu][diagnostics]") {
    auto compilation = compile_source(
        "import gpu\n@kernel\nfunc sarajevo(_ t: gpu.ThreadInfo, _ y: WriteSpan<f32>) {}\n"
        "func main() {}");
    auto diagnostic = find(*compilation, "E0601");
    REQUIRE(diagnostic);
    REQUIRE(diagnostic->labels.size() == 1);
    CHECK(compilation->sources.text(diagnostic->labels[0].span) == "kernel");
    CHECK(diagnostic->notes.at(1).find("gpu.GridWrite<f32>") != std::string::npos);
    auto json = compilation->diagnostics.render_json(compilation->sources);
    CHECK(json.find("\"E0601\"") != std::string::npos);
    CHECK(json.find("gpu.GridWrite<f32>") != std::string::npos);
}

TEST_CASE("kernels are dispatched, never called", "[gpu][diagnostics]") {
    auto compilation = compile_source(R"(import gpu
@kernel
func varna(_ t: gpu.ThreadInfo, _ x: Int) {}
func main() { varna(gpu.ThreadInfo, 67) }
)");
    auto diagnostic = find(*compilation, "E0602");
    REQUIRE(diagnostic);
    CHECK(covered(*compilation, *diagnostic).starts_with("varna("));
    REQUIRE(diagnostic->labels.size() == 1);
    CHECK(diagnostic->labels[0].message == "kernel declared here");
    CHECK(diagnostic->notes.at(0).find("device.run(varna") != std::string::npos);
}

TEST_CASE("kernels form dispatch contracts in MIR", "[gpu][mir]") {
    auto compilation = compile_source(R"(import gpu
struct Prizren { let a: f32; let b: (u8, Bool) }
@kernel
func skopje(_ t: gpu.ThreadInfo, _ p: Prizren, _ x: ReadSpan<f32>, _ y: gpu.GridWrite<i32>) {}
@kernel
func ulcinj(_ t: gpu.ThreadInfo, _ y: gpu.GridWrite<u8>) {}
@kernel
func tetovo(_ t: gpu.ThreadInfo) {}
func main() {
    let kotor = skopje
    let budva = ulcinj
    let bar = tetovo
    _ = (kotor, budva, bar)
}
)",
                                      [] {
                                          CompileOptions options;
                                          options.target.triple = "arm64-macos";
                                          return options;
                                      }());
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    const auto& module = compilation->module;
    REQUIRE(module.entries.size() == 3);
    const auto& types = module.types;
    using Kind = mir::EntryParameter::Kind;
    const auto& skopje = module.entries[0];
    CHECK(skopje.name == "Main.skopje");
    REQUIRE(skopje.parameters.size() == 3);
    CHECK(skopje.parameters[0].kind == Kind::Value);
    CHECK(skopje.parameters[1].kind == Kind::ReadSpan);
    CHECK(skopje.parameters[2].kind == Kind::GridWrite);
    CHECK(types[skopje.parameters[2].host].name == "WriteSpan<i32>");
    CHECK(types[skopje.arguments].name == "(Main.Prizren, ReadSpan<f32>, WriteSpan<i32>)");
    CHECK(types[module.entries[1].arguments].name == "WriteSpan<u8>");
    CHECK(types[module.entries[2].arguments].name == "()");
    CHECK(types[module.entries[2].reference].name == "gpu.Kernel<()>");
    for (const auto& kernel : module.entries) {
        CHECK(module.functions[kernel.function.value].gpu_entry);
    }
    auto dump = mir::dump(module);
    CHECK(dump.starts_with("mir 1 target=arm64-apple-macosx libc=on borrow-check=on "
                           "overflow-checks=on gpu=metal3.1\n"));
    CHECK(dump.find("kernel 0 Main.skopje @") != std::string::npos);
    CHECK(dump.find("kernel-reference") != std::string::npos);
}

TEST_CASE("MIR rejects broken kernel contracts", "[gpu][mir][hardening]") {
    auto source = R"(import gpu
@kernel
func izmir(_ t: gpu.ThreadInfo, _ x: ReadSpan<f32>, _ y: gpu.GridWrite<f32>) {}
func main() { let edirne = izmir
    _ = edirne }
)";
    auto tamper = [&](auto change, std::string_view message) {
        auto compilation = compile_source(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        change(compilation->module);
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(compilation->module, diagnostics));
        REQUIRE(!diagnostics.all().empty());
        INFO(diagnostics.all()[0].message);
        CHECK(diagnostics.all()[0].message.find(message) != std::string::npos);
    };
    tamper(
        [](mir::Module& module) {
            module.entries[0].parameters[0].kind = mir::EntryParameter::Kind::GridWrite;
        },
        "breaks its kind's contract");
    tamper(
        [](mir::Module& module) {
            module.entries[0].parameters[1].kind = mir::EntryParameter::Kind::Value;
        },
        "breaks its kind's contract");
    tamper([](mir::Module& module) { module.entries[0].arguments = module.entries[0].info; },
           "arguments or reference type");
    tamper(
        [](mir::Module& module) {
            module.functions[module.entries[0].function.value].gpu_entry = false;
        },
        "differ from the kernel table");
    tamper([](mir::Module& module) { module.entries.clear(); }, "differ from the kernel table");
    tamper(
        [](mir::Module& module) {
            for (auto& function : module.functions) {
                for (auto& block : function.blocks) {
                    for (auto& instruction : block.instructions) {
                        if (instruction.op == mir::Op::KernelReference) {
                            instruction.integer = 67;
                        }
                    }
                }
            }
        },
        "kernel reference requires");
    tamper(
        [](mir::Module& module) {
            auto& main = module.functions[module.main.value];
            for (auto& block : main.blocks) {
                for (auto& instruction : block.instructions) {
                    if (instruction.op == mir::Op::KernelReference) {
                        instruction.op = mir::Op::Call;
                        instruction.callee = module.entries[0].function;
                        instruction.result = {};
                    }
                }
            }
        },
        "dispatch");
}

TEST_CASE("device operations reached from host code are E0607 with the call chain",
          "[gpu][diagnostics]") {
    const std::string helpers = R"(import builtin
import gpu
func bump(_ p: *mut u32) -> u32 { unsafe { return builtin.raw_gpu_atomic<u32>(0, p, 67) } }
func tally(_ p: *mut u32) -> u32 { return bump(p) }
)";
    auto device_only = compile_source(helpers + R"(
@kernel
func kotor(_ t: gpu.ThreadInfo, _ a: gpu.UnsafeGridWrite<u32>) {}
func main() {}
)");
    INFO(device_only->diagnostics.render_text(device_only->sources));
    CHECK(device_only->ok());
    auto hosted = compile_source(helpers + R"(
func main() {
    var v: u32 = 0
    unsafe { let _ = tally(&v) }
}
)");
    INFO(hosted->diagnostics.render_text(hosted->sources));
    auto diagnostic = find(*hosted, "E0607");
    REQUIRE(diagnostic);
    CHECK(diagnostic->message == "'raw_gpu_atomic' runs only on the GPU, but host code reaches it");
    CHECK(hosted->sources.text(diagnostic->span).find("raw_gpu_atomic") != std::string::npos);
    REQUIRE(diagnostic->labels.size() == 3);
    CHECK(diagnostic->labels[0].message == "called from Main.tally");
    CHECK(diagnostic->labels[1].message == "called from Main.main");
    CHECK(hosted->sources.text(diagnostic->labels[1].span) == "tally(&v)");
    CHECK(diagnostic->labels[2].message == "reached from the program's entry point");
    CHECK(hosted->diagnostics.error_count() == 1);
    auto json = hosted->diagnostics.render_json(hosted->sources);
    CHECK(json.find("\"E0607\"") != std::string::npos);
    auto pointed = compile_source(helpers + R"(
func main() {
    let f: (*mut u32) -> u32 = bump
}
)");
    INFO(pointed->diagnostics.render_text(pointed->sources));
    auto through = find(*pointed, "E0607");
    REQUIRE(through);
    CHECK(through->labels.back().message == "reached through a function value");
    CompileOptions options;
    options.test = true;
    auto tested = compile_source(helpers + R"(
import test
@test func edirne() {
    var v: u32 = 0
    unsafe { let _ = bump(&v) }
}
)",
                                 options);
    INFO(tested->diagnostics.render_text(tested->sources));
    auto from_test = find(*tested, "E0607");
    REQUIRE(from_test);
    CHECK(from_test->labels.back().message.starts_with("reached from test "));
}

TEST_CASE("generic kernels are instantiated per argument, also from generic host code",
          "[gpu][diagnostics][generic]") {
    auto compilation = compile_source(R"(import core
import gpu
@kernel
func kopya<T: BitwiseCopyable>(_ t: gpu.ThreadInfo, _ x: ReadSpan<T>, _ y: gpu.GridWrite<T>) {}
func copyAll<T: BitwiseCopyable>(_ device: gpu.Device, _ x: ReadSpan<T>, _ y: WriteSpan<T>) -> Result<(), gpu.Error> {
    return device.run(kopya<T>, grid: (x.count, 1, 1), group: (32, 1, 1), (x, consume y))
}
func main() {
    let device = gpu.Device.system()
    var a: [*mut Int; 1] = [nil]
    var b: [*mut Int; 1] = [nil]
    switch device {
    case .ok(let d): let _ = copyAll(d, core.read_span(a), core.write_span(&b))
    case .err(_): return
    }
}
)");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    auto diagnostic = find(*compilation, "E0600");
    REQUIRE(diagnostic);
    CHECK(diagnostic->message ==
          "kernel Main.kopya<*mut i64> cannot take elements of type '*mut i64'");
    CHECK(compilation->sources.text(diagnostic->span) == "kopya");
    REQUIRE(!diagnostic->labels.empty());
    CHECK(diagnostic->labels[0].message == "kernel declared here");
}
