#include "gpu_intrinsics.h"
#include "gpu_support.h"
#include "yugo/driver.h"
#include "yugo/gpu_profiles.h"
#include "yugo/msl.h"
#include <sstream>

using namespace yugo;
using gpu_test::compile_source;
using gpu_test::find;

namespace {
std::string kernel_with(const std::string& helpers, const std::string& body) {
    return "import core\nimport gpu\n" + helpers +
           "\n@kernel\nfunc kotor(_ t: gpu.ThreadInfo, _ x: ReadSpan<f32>, _ y: "
           "gpu.GridWrite<f32>) "
           "{\n" +
           body + "\n}\nfunc main() {}\n";
}
}

TEST_CASE("device code is checked against the GPU profile with its call chain",
          "[gpu][device][diagnostics]") {
    struct Case {
        std::string helpers, body, code, message;
    };
    std::vector<Case> cases{
        {"func budva(_ n: Int) -> Int { var b: core.Buffer<Int> = [1, 2]\n return b.count() + n }",
         "y.write(t.global_index, f32(budva(67)))", "E0603", "cannot exist on the GPU"},
        {"func budva() { print(67) }", "budva()", "E0603", "print is not available on the GPU"},
        {"func budva(_ n: Int) -> Int { if n == 0 { return 67 }\n return budva(n - 1) }",
         "y.write(t.global_index, f32(budva(3)))", "E0605", "cannot recurse"},
        {"func budva(_ v: f32) -> f32 { let wide = f64(v)\n return f32(wide * 2.0) }",
         "y.write(t.global_index, budva(x[0]))", "E0604", "f64 is not available on metal3.1"},
        {"let ohrid: Int = 67\nfunc budva() -> Int { return ohrid }",
         "y.write(t.global_index, f32(budva()))", "E0603", "global variables are not available"},
        {"@extern(\"C\") unsafe func budva_c() -> i32\nfunc budva() -> i32 { unsafe { return "
         "budva_c() } }",
         "y.write(t.global_index, f32(budva()))", "E0603", "foreign function"},
        {"func budva(_ f: (Int) -> Int) -> Int { return f(67) }\nfunc plus(_ v: Int) -> Int { "
         "return v + 1 }",
         "y.write(t.global_index, f32(budva(plus)))", "E0603", "function pointers"},
        {"func budva(_ n: Int) -> Int { become plus(n) }\nfunc plus(_ v: Int) -> Int { "
         "return v + 1 }",
         "y.write(t.global_index, f32(budva(67)))", "E0603", "guaranteed tail calls"},
    };
    for (const auto& ohrid : cases) {
        INFO(ohrid.helpers);
        CompileOptions options;
        options.target.triple = "arm64-macos";
        auto compilation = compile_source(kernel_with(ohrid.helpers, ohrid.body), options);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        auto diagnostic = find(*compilation, ohrid.code);
        REQUIRE(diagnostic);
        CHECK(diagnostic->message.find(ohrid.message) != std::string::npos);
        REQUIRE(!diagnostic->labels.empty());
        CHECK(diagnostic->labels.back().message == "reached from kernel Main.kotor");
        CHECK(compilation->sources.text(diagnostic->labels.back().span) == "kotor");
    }
}

TEST_CASE("entry points get stable symbols and a binding model", "[gpu][device]") {
    mir::Module module;
    for (const char* name : {"Main.izmir", "Main.izmir<f32>", "Main_izmir_f32_", "Main.pec"}) {
        mir::Entry entry;
        entry.name = name;
        module.entries.push_back(entry);
    }
    auto symbols = device::entry_symbols(module);
    REQUIRE(symbols.size() == 4);
    CHECK(symbols[0] == "yugo_kernel_Main_izmir");
    CHECK(symbols[1] == "yugo_kernel_Main_izmir_f32_");
    CHECK(symbols[2] == "yugo_kernel_Main_izmir_f32__2");
    CHECK(symbols[3] == "yugo_kernel_Main_pec");
    auto c =
        compile_source("import gpu\n@kernel\nfunc kotor(_ t: gpu.ThreadInfo, _ scale: f32, "
                       "_ x: ReadSpan<f32>, _ y: gpu.GridWrite<u16>, _ g: gpu.GroupWrite<f32, "
                       "64>) {\n    y.write(t.global_index, u16(x[0] * scale))\n}\nfunc main() "
                       "{}\n");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    REQUIRE(c->device);
    auto entries = device::reflect(c->module, *c->device);
    REQUIRE(entries.size() == 1);
    const auto& entry = entries[0];
    CHECK(entry.symbol == c->device->symbols[0]);
    // (f32, ReadSpan<f32>, WriteSpan<u16>), placed by alignment: the spans at 0 and 16, the
    // f32 at 32, then tail padding to 40.
    CHECK(entry.argument_size == 40);
    CHECK(entry.argument_alignment == 8);
    REQUIRE(entry.resources.size() == 2);
    CHECK(entry.resources[0].offset == 0);
    CHECK(entry.resources[0].element_size == 4);
    CHECK_FALSE(entry.resources[0].writable);
    CHECK(entry.resources[1].offset == 16);
    CHECK(entry.resources[1].element_size == 2);
    CHECK(entry.resources[1].writable);
    CHECK(entry.group_capacity == 64);
    CHECK_FALSE(entry.full_subgroups);
}

TEST_CASE("GPU vectors hold 2 to 4 lanes", "[gpu][device][vector][diagnostics]") {
    // Metal's vector types end at 4 lanes; 8- and 16-lane vectors stay on the CPU.
    CompileOptions options;
    options.target.triple = "arm64-macos";
    auto compilation = compile_source(kernel_with("import simd\nfunc budva(_ x: f32) -> f32 {\n"
                                                  "    let v = simd.Vector<f32, 8>(lanes: [x; 8])\n"
                                                  "    return v.lanes[7]\n}",
                                                  "y.write(t.global_index, budva(x[0]))"),
                                      options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    auto diagnostic = find(*compilation, "E0604");
    REQUIRE(diagnostic);
    CHECK(diagnostic->message ==
          "'simd.Vector<f32, 8>' is not available on metal3.1: GPU vectors hold 2 to 4 lanes");
    CHECK(compilation->sources.text(diagnostic->span) ==
          "let v = simd.Vector<f32, 8>(lanes: [x; 8])");
    CHECK(diagnostic->labels.back().message == "reached from kernel Main.kotor");
    REQUIRE(diagnostic->notes.size() == 1);
    CHECK(diagnostic->notes[0] == "use vectors of at most 4 lanes, or an array, in device code");
    auto wide = compile_source("import gpu\nimport simd\n@kernel\nfunc kotor(_ t: gpu.ThreadInfo, "
                               "_ x: ReadSpan<simd.Vector<u8, 16>>, _ y: "
                               "gpu.GridWrite<simd.Vector<u8, 4>>) {}\nfunc main() {}\n",
                               options);
    auto parameter = find(*wide, "E0604");
    REQUIRE(parameter);
    CHECK(parameter->message.starts_with("'simd.Vector<u8, 16>' is not available"));
    CHECK(wide->diagnostics.all().size() == 1);
}

TEST_CASE("call chains name every call from the kernel", "[gpu][device][diagnostics]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    auto compilation = compile_source(
        kernel_with("func izmir() { print(67) }\nfunc edirne() { izmir() }\nfunc bursa() { "
                    "edirne() }",
                    "bursa()"),
        options);
    auto diagnostic = find(*compilation, "E0603");
    REQUIRE(diagnostic);
    REQUIRE(diagnostic->labels.size() == 4);
    CHECK(diagnostic->labels[0].message == "called from Main.edirne");
    CHECK(diagnostic->labels[1].message == "called from Main.bursa");
    CHECK(diagnostic->labels[2].message == "called from Main.kotor");
    CHECK(compilation->sources.text(diagnostic->labels[2].span) == "bursa()");
}

TEST_CASE("without a GPU target only target-independent rules apply", "[gpu][device]") {
    CompileOptions options;
    options.target.triple = "arm64-linux";
    auto compilation =
        compile_source(kernel_with("func budva(_ v: f32) -> f32 { return f32(f64(v) * 2.0) }",
                                   "y.write(t.global_index, budva(x[0]))"),
                       options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    CHECK(compilation->ok());
    CHECK(compilation->module.devices.empty());
    REQUIRE(compilation->device);
}

TEST_CASE("address spaces specialize helpers and reject mixed pointers", "[gpu][device]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    auto valid = compile_source(
        kernel_with("func first(_ s: ReadSpan<f32>) -> f32 { return s[0] }",
                    "let local: [f32; 2] = [1.0, 2.0]\n"
                    "y.write(t.global_index, first(core.read_span(local)) + first(x))"),
        options);
    INFO(valid->diagnostics.render_text(valid->sources));
    REQUIRE(valid->ok());
    REQUIRE(valid->device);
    size_t first = 0;
    for (const auto& instance : valid->device->instances) {
        first += valid->module.functions[instance.function.value].name == "Main.first";
    }
    CHECK(first == 2);
    auto source = msl::emit(valid->module, *valid->device, valid->sources).source;
    CHECK(source.find("device const float* ptr;") != std::string::npos);
    CHECK(source.find("thread const float* ptr;") != std::string::npos);
    auto mixed = compile_source(
        kernel_with("func pick(_ a: ReadSpan<f32>, _ b: ReadSpan<f32>, _ first: Bool) -> "
                    "ReadSpan<f32> from (a, b) {\n if first { return a }\n return b }",
                    "let local: [f32; 2] = [1.0, 2.0]\n"
                    "let s = pick(core.read_span(local), x, t.global_index.value == 0)\n"
                    "y.write(t.global_index, s[0])"),
        options);
    auto conflict = find(*mixed, "E0606");
    INFO(mixed->diagnostics.render_text(mixed->sources));
    REQUIRE(conflict);
    CHECK(conflict->message.find("both GPU buffer memory and a thread's own memory") !=
          std::string::npos);
    REQUIRE(conflict->labels.size() == 1);
    CHECK(conflict->labels[0].message == "points into a thread's own memory here");
}

TEST_CASE("GPU atomics are checked for their element, operation and memory",
          "[gpu][device][diagnostics]") {
    struct Case {
        std::string helpers, body, code, message;
    };
    std::vector<Case> cases{
        {"", "let _ = a.fetch_min(0, 1.5)", "E0604",
         "atomic minimum of f32 is not available on metal3.1"},
        {"", "let _ = a.fetch_and(0, 1.5)", "E0603", "atomic and needs integer elements"},
        {"func budva() -> i32 {\n var local: i32 = 0\n unsafe {\n let p: *mut i32 = &local\n "
         "return builtin.raw_gpu_atomic<i32>(0, p, 67) } }",
         "let _ = budva()", "E0603", "need GPU buffer or group memory, not a thread's own memory"},
        {"func budva(_ p: *mut i64) -> i64 {\n unsafe { return builtin.raw_gpu_atomic<i64>(0, p, "
         "67) "
         "} }",
         "var v: i64 = 0\nunsafe { let _ = budva(&v) }", "E0604",
         "64-bit atomics are not available on metal3.1"},
        {"func budva(_ p: *mut u32, _ kind: u32) -> u32 {\n unsafe { return "
         "builtin.raw_gpu_atomic<u32>(kind, p, 67) } }",
         "var v: u32 = 0\nlet kind: u32 = if b.count() == 0 { 1 } else { 2 }\nunsafe { let _ = "
         "budva(&v, kind) }",
         "E0603", "operation must be a literal code"},
    };
    for (const auto& ohrid : cases) {
        INFO(ohrid.helpers << ohrid.body);
        CompileOptions options;
        options.target.triple = "arm64-macos";
        auto compilation = compile_source(
            "import builtin\nimport gpu\n" + ohrid.helpers +
                "\n@kernel\nfunc kotor(_ t: gpu.ThreadInfo, _ a: gpu.AtomicSpan<f32>, _ b: "
                "gpu.AtomicSpan<u32>) {\n" +
                ohrid.body + "\n}\nfunc main() {}\n",
            options);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        auto diagnostic = find(*compilation, ohrid.code);
        REQUIRE(diagnostic);
        CHECK(diagnostic->message.find(ohrid.message) != std::string::npos);
        REQUIRE(!diagnostic->labels.empty());
        CHECK(diagnostic->labels.back().message == "reached from kernel Main.kotor");
    }
}

TEST_CASE("GPU atomics emit relaxed MSL atomics in their address space", "[gpu][device]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    auto compilation = compile_source(std::string(gpu_test::atomics_program) + "func main() {}\n",
                                      options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    REQUIRE(compilation->device);
    auto source = msl::emit(compilation->module, *compilation->device, compilation->sources).source;
    CHECK(source.find("atomic_fetch_add_explicit((device atomic_uint*)") != std::string::npos);
    CHECK(source.find("atomic_fetch_sub_explicit((device atomic_float*)") != std::string::npos);
    CHECK(source.find("yugo_compare_exchange((device atomic_int*)") != std::string::npos);
    CHECK(source.find("memory_order_relaxed") != std::string::npos);
    CHECK(source.find("[[thread_index_in_threadgroup]]") != std::string::npos);
}

TEST_CASE("group memory is checked against the GPU target", "[gpu][device][group][diagnostics]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    auto large = compile_source("import gpu\n@kernel\nfunc kotor(_ t: gpu.ThreadInfo, _ a: "
                                "gpu.GroupWrite<u32, 4096>, _ b: gpu.GroupAtomics<u32, 4097>) "
                                "{}\nfunc main() {}\n",
                                options);
    auto size = find(*large, "E0604");
    REQUIRE(size);
    CHECK(size->message == "kernel Main.kotor needs 32772 bytes of group memory; metal3.1 has 32768");
    CHECK(large->sources.text(size->span) == "kotor");
    // Metal has f32 atomics only in GPU buffers.
    auto floats = compile_source("import gpu\n@kernel\nfunc kotor(_ t: gpu.ThreadInfo, _ a: "
                                 "gpu.GroupAtomics<f32, 64>) {\n let _ = a.fetch_add(0, 1.5)\n}\n"
                                 "func main() {}\n",
                                 options);
    auto group_float = find(*floats, "E0604");
    REQUIRE(group_float);
    CHECK(group_float->message == "f32 atomics in group memory are not available on metal3.1");
    CHECK(group_float->labels.back().message == "reached from kernel Main.kotor");
    auto mixed = compile_source(
        "import core\nimport gpu\nfunc pick(_ a: ReadSpan<f32>, _ b: ReadSpan<f32>, _ first: Bool) "
        "-> ReadSpan<f32> from (a, b) {\n if first { return a }\n return b }\n@kernel\nfunc "
        "kotor(_ t: gpu.ThreadInfo, _ y: gpu.GridWrite<f32>, _ s: gpu.GroupWrite<f32, 64>) {\n"
        "let r = gpu.barrier(consume s)\nlet local: [f32; 2] = [1.0, 2.0]\nlet v = "
        "pick(core.read_span(local), r.span(), t.global_index.value == 0)\ny.write(t.global_index, "
        "v[0])\n}\nfunc main() {}\n",
        options);
    INFO(mixed->diagnostics.render_text(mixed->sources));
    auto conflict = find(*mixed, "E0606");
    REQUIRE(conflict);
    CHECK(conflict->message.find("both group memory and a thread's own memory") !=
          std::string::npos);
}

TEST_CASE("one helper specializes for thread, buffer and group memory",
          "[gpu][device][group]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    auto compilation = compile_source(R"(import core
import gpu
func first(_ s: ReadSpan<f32>) -> f32 { return s[0] }
@kernel
func kotor(_ t: gpu.ThreadInfo, _ x: ReadSpan<f32>, _ y: gpu.GridWrite<f32>,
           _ scratch: gpu.GroupWrite<f32, 64>) {
    let local: [f32; 2] = [1.0, 2.0]
    scratch.write(t.local_index, x[0])
    let r = gpu.barrier(consume scratch)
    y.write(t.global_index, first(core.read_span(local)) + first(x) + first(r.span()))
}
func main() {}
)",
                                      options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    REQUIRE(compilation->device);
    size_t instances = 0;
    for (const auto& instance : compilation->device->instances) {
        instances += compilation->module.functions[instance.function.value].name == "Main.first";
    }
    CHECK(instances == 3);
    auto source = msl::emit(compilation->module, *compilation->device, compilation->sources).source;
    CHECK(source.find("threadgroup const float* ptr;") != std::string::npos);
    CHECK(source.find("device const float* ptr;") != std::string::npos);
    CHECK(source.find("thread const float* ptr;") != std::string::npos);
}

TEST_CASE("group memory emits zeroed threadgroup arrays and barriers", "[gpu][device][group]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    auto compilation = compile_source(std::string(gpu_test::group_program) + "func main() {}\n",
                                      options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    auto source = msl::emit(compilation->module, *compilation->device, compilation->sources).source;
    CHECK(source.find("threadgroup uint yugo_g2[64];") != std::string::npos);
    CHECK(source.find("for (uint e = yugo_index; e < 64u; e += yugo_extent.x * yugo_extent.y * "
                      "yugo_extent.z) { yugo_g2[e] = {}; }") != std::string::npos);
    CHECK(source.find("threadgroup_barrier(mem_flags::mem_threadgroup);") != std::string::npos);
    CHECK(source.find("atomic_fetch_add_explicit((threadgroup atomic_uint*)") != std::string::npos);
}

TEST_CASE("subgroup operations are checked for their values and the GPU",
          "[gpu][device][subgroup][diagnostics]") {
    auto source =
        std::string("import gpu\n@kernel\nfunc kotor(_ t: gpu.ThreadInfo, _ y: "
                    "gpu.GridWrite<u32>) {\n let all = gpu.subgroup_sum(t.subgroup_lane == "
                    "0)\n let v: u32 = if all { 1 } else { 0 }\n y.write(t.global_index, v)\n}"
                    "\nfunc main() {}\n");
    CompileOptions options;
    options.target.triple = "arm64-macos";
    auto boolean = compile_source(source, options);
    auto diagnostic = find(*boolean, "E0603");
    REQUIRE(diagnostic);
    CHECK(diagnostic->message == "subgroup sum takes i32, u32 or f32 values, not 'Bool'");
    CHECK(diagnostic->labels.back().message == "reached from kernel Main.kotor");
    // Vulkan's subgroup width varies by device.
    CompileOptions vulkan;
    vulkan.target.triple = "arm64-linux";
    vulkan.devices.push_back(DeviceTarget("vulkan1.3"));
    auto varying = compile_source(
        "import gpu\n@kernel\nfunc kotor(_ t: gpu.ThreadInfo, _ y: gpu.GridWrite<u32>) {\n "
        "y.write(t.global_index, gpu.subgroup_sum(t.subgroup_lane))\n}\nfunc main() {}\n",
        vulkan);
    INFO(varying->diagnostics.render_text(varying->sources));
    auto width = find(*varying, "E0604");
    REQUIRE(width);
    CHECK(width->message == "subgroup operations need a fixed subgroup width; vulkan1.3's varies");
}

TEST_CASE("structured control flow nests blocks and loops", "[gpu][device][structure]") {
    using K = device::Structured::Kind;
    auto function = [](std::vector<std::pair<mir::TermKind, std::pair<uint32_t, uint32_t>>> edges) {
        mir::Function result;
        result.blocks.resize(edges.size() + 1);
        for (size_t b = 0; b < edges.size(); ++b) {
            auto& terminator = result.blocks[b + 1].terminator;
            terminator.kind = edges[b].first;
            terminator.first = mir::BlockId{edges[b].second.first};
            terminator.second = mir::BlockId{edges[b].second.second};
        }
        return result;
    };
    auto diamond = function({{mir::TermKind::Branch, {2, 3}},
                             {mir::TermKind::Jump, {4, 0}},
                             {mir::TermKind::Jump, {4, 0}},
                             {mir::TermKind::Return, {0, 0}}});
    std::string error;
    auto tree = device::structure(diamond, error);
    REQUIRE(error.empty());
    REQUIRE(tree.body.size() == 3);
    CHECK(tree.body[0].kind == K::Block);
    CHECK(tree.body[1].kind == K::Code);
    CHECK(tree.body[1].block.value == 4);
    REQUIRE(tree.body[0].body.size() == 2);
    const auto& choice = tree.body[0].body[1];
    CHECK(choice.kind == K::If);
    CHECK(choice.body.back().kind == K::Break);
    CHECK(choice.body.back().depth == 0);
    auto loop = function({{mir::TermKind::Jump, {2, 0}},
                          {mir::TermKind::Branch, {3, 4}},
                          {mir::TermKind::Jump, {2, 0}},
                          {mir::TermKind::Return, {0, 0}}});
    tree = device::structure(loop, error);
    REQUIRE(error.empty());
    REQUIRE(tree.body.size() == 2);
    CHECK(tree.body[1].kind == K::Loop);
    auto tangled = function({{mir::TermKind::Branch, {2, 3}},
                             {mir::TermKind::Jump, {3, 0}},
                             {mir::TermKind::Jump, {2, 0}}});
    tree = device::structure(tangled, error);
    CHECK(error.find("irreducible control flow") != std::string::npos);
}

TEST_CASE("--emit-msl needs kernels and a Metal target", "[gpu][device][diagnostics]") {
    TempDirectory sarajevo;
    auto plain = sarajevo.path() / "plain.yugo";
    auto kernel = sarajevo.path() / "kernel.yugo";
    std::string error;
    REQUIRE(write_file(plain, "func main() {}", error));
    REQUIRE(write_file(
        kernel, "import gpu\n@kernel\nfunc kotor(_ t: gpu.ThreadInfo) {}\nfunc main() {}", error));
    auto run = [&](std::vector<std::string> arguments) {
        std::ostringstream out, err;
        auto code = run_driver(arguments, out, err);
        return std::make_pair(code, err.str());
    };
    auto [none, none_text] = run({"--emit-msl", plain.string()});
    CHECK(none == 1);
    CHECK(none_text.find("needs a program with GPU entry points") != std::string::npos);
    auto [cuda, cuda_text] = run({"--emit-msl", "--gpu-target=sm_90", kernel.string()});
    CHECK(cuda == 1);
    CHECK(cuda_text.find("needs a Metal GPU target") != std::string::npos);
    auto [metal, metal_text] = run({"--emit-msl", "--target=arm64-macos", kernel.string()});
    INFO(metal_text);
    CHECK(metal == 0);
}

TEST_CASE("16-bit floats need the device's support", "[gpu][device][diagnostics][f16]") {
    for (std::string type : {"f16", "bf16"}) {
        CompileOptions vulkan;
        vulkan.target.triple = "arm64-linux";
        vulkan.devices.push_back(DeviceTarget("vulkan1.3"));
        auto izmir = compile_source("import gpu\n@kernel\nfunc kotor(_ t: gpu.ThreadInfo, _ x: "
                                    "ReadSpan<f32>, _ y: gpu.GridWrite<f32>) {\n    let izmir = " +
                                        type +
                                        "(x[0])\n    y.write(t.global_index, f32(izmir))\n}\n"
                                        "func main() {}\n",
                                    vulkan);
        INFO(izmir->diagnostics.render_text(izmir->sources));
        if (type == "f16") {
            REQUIRE(izmir->ok());
            REQUIRE(izmir->device);
            auto backend = device_backend(*izmir->module.device_target());
            REQUIRE(backend);
            auto code = backend->emit(izmir->module, *izmir->device, izmir->sources);
            REQUIRE_FALSE(code.problem);
            REQUIRE(code.units.size() == 1);
            CHECK(code.units[0].find("float16_t(") != std::string::npos);
        } else {
            auto unavailable = find(*izmir, "E0604");
            REQUIRE(unavailable);
            CHECK(unavailable->message == "bf16 is not available on vulkan1.3");
            CHECK(izmir->sources.text(unavailable->span) == "let izmir = bf16(x[0])");
            REQUIRE(unavailable->notes.size() == 1);
            CHECK(unavailable->notes[0].find("bf16 arithmetic") != std::string::npos);
        }
        CompileOptions metal;
        metal.target.triple = "arm64-macos";
        auto subgroup =
            compile_source("import gpu\n@kernel\nfunc kotor(_ t: gpu.ThreadInfo, _ x: ReadSpan<" +
                               type + ">, _ y: gpu.GridWrite<" + type +
                               ">) {\n    y.write(t.global_index, gpu.subgroup_sum(x[0]))\n}\nfunc "
                               "main() {}\n",
                           metal);
        INFO(subgroup->diagnostics.render_text(subgroup->sources));
        auto sum = find(*subgroup, "E0603");
        REQUIRE(sum);
        CHECK(sum->message == "subgroup sums of '" + type + "' values would round at every step");
        REQUIRE(sum->notes.size() == 1);
        CHECK(sum->notes[0].starts_with("widen to f32 first"));
        auto moved = compile_source(
            "import gpu\n@kernel\nfunc kotor(_ t: gpu.ThreadInfo, _ x: ReadSpan<" + type +
                ">, _ y: gpu.GridWrite<" + type +
                ">) {\n    let v = gpu.subgroup_max(x[0])\n    let w = gpu.subgroup_shuffle_xor(v, "
                "mask: 3)\n    y.write(t.global_index, gpu.subgroup_broadcast(gpu.subgroup_min(w), "
                "lane: 1))\n}\nfunc main() {}\n",
            metal);
        INFO(moved->diagnostics.render_text(moved->sources));
        CHECK(moved->ok());
    }
}

namespace {
CompileOptions varna_profile(std::string target = "metal3.1", bool simulator = false) {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    options.devices.emplace_back(std::move(target));
    options.gpu_is_simulator = simulator;
    return options;
}
const char* ohrid_intrinsics = R"(import core
import gpu
import metal
import target

func mostar<T: core.Integer>(_ x: T) -> T {
    const if target.gpu_is_metal && !target.gpu_is_simulator {
        unsafe {
            return gpu.native(.msl, """
                uint bridge = {x};
                {{ {result} = metal::reverse_bits(bridge); }}
                """, participation: .lane, x: in x, result: out T)
        }
    } else {
        return core.reverse_bits(x)
    }
}
@kernel func vardar(_ t: gpu.ThreadInfo, _ y: gpu.GridWrite<f32>) {
    let n = f32(core.reverse_bits(mostar(t.global_index.value)))
    const if target.gpu_is_metal {
        y.write(t.global_index, metal.simd_sum(n))
    } else {
        y.write(t.global_index, n)
    }
}
)";
} // namespace

TEST_CASE("GPU specialization isolates inline MSL, simulation and checking profiles",
          "[gpu][gpu-native]") {
    auto invalid = std::string(ohrid_intrinsics);
    std::string index = "t.global_index.value";
    invalid.replace(invalid.find(index), index.size(), "Int(" + index + ")");
    auto bad = compile_source(invalid, varna_profile());
    REQUIRE(find(*bad, "E0616"));
    for (auto profile : {"metal3.1", "sm_80", "vulkan1.3", "metal3.2"}) {
        for (bool simulator : {false, true}) {
            INFO(profile << " simulated " << simulator);
            auto c = compile_source(ohrid_intrinsics, varna_profile(profile, simulator));
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            REQUIRE(c->device);
            bool apple = std::string_view(profile).starts_with("metal");
            bool native = false;
            for (const auto& function : c->module.functions) {
                native |= !function.gpu_native_blocks.empty();
            }
            CHECK(native == (apple && !simulator));
            if (apple) {
                auto source = msl::emit(c->module, *c->device, c->sources).source;
                CHECK(source.find("metal::reverse_bits(") != std::string::npos);
                CHECK(source.find("metal::simd_sum(") != std::string::npos);
                CHECK((source.find("uint bridge = yugo_native_0;") != std::string::npos) ==
                      !simulator);
                CHECK(source.find("{result}") == std::string::npos);
            }
        }
    }
}

TEST_CASE("GPU templates explain invalid contracts and source ranges",
          "[gpu][gpu-native][diagnostics]") {
    struct Case {
        std::string args, code;
    };
    const Case cases[] = {
        {R"(.ptx, "{r} = {v};", participation: .lane, v: in n, r: out u32)", "E0617"},
        {R"(.msl, "{r} = {v};", v: in n, r: out u32)", "E0617"},
        {R"(.msl, "{r} = {v};", participation: .group, v: in n, r: out u32)", "E0617"},
        {R"(.msl, "{r} = {v};", participation: .lane, v: in n, r: out Bool)", "E0616"},
        {R"(.msl, "{r} = {v};", participation: .lane, v: in n, v: out u32)", "E0616"},
        {R"(.msl, "{v};", participation: .lane, v: in n)", "E0616"},
        {R"(.msl, "{r} = {v};", participation: .lane, v: in n, r: out u32, s: out f32)", "E0616"},
        {R"(.msl, "{r} = {missing};", participation: .lane, v: in n, r: out u32)", "E0615"},
        {R"(.msl, "{r} = {v;", participation: .lane, v: in n, r: out u32)", "E0615"},
        {R"(.msl, "}} {r} = 67;", participation: .lane, r: out u32)", "E0615"},
        {R"(.msl, "{r} = metal::simd_sum({v});", participation: .lane, v: in n, r: out u32)",
         "E0615"},
        {R"(.msl, "#include <x>\n{r} = 67;", participation: .lane, r: out u32)", "E0615"},
        {R"(.msl, "return {r};", participation: .lane, r: out u32)", "E0615"},
        {R"(.msl, "{r} = 67; // {x}", participation: .lane, r: out u32, x: in n)", "E0615"},
        {R"(.msl, "{r} = 67;", participation: .lane, r: out *u32)", "E0616"},
        {R"(.msl, "{r} = 67;", participation: .lane, r: inout n)", "E0616"},
        {".msl, \"" + std::string(16385, ' ') + "\", participation: .lane, r: out u32", "E0615"},
    };
    for (const auto& item : cases) {
        INFO(item.args);
        auto c = compile_source("import gpu\nfunc edirne(_ n: u32) -> u32 { unsafe { return "
                                "gpu.native(" +
                                    item.args + ") } }",
                                varna_profile());
        INFO(c->diagnostics.render_text(c->sources));
        auto d = find(*c, item.code);
        REQUIRE(d);
        CHECK(c->diagnostics.render_json(c->sources).find(item.code) != std::string::npos);
        if (item.args.find("missing") != std::string::npos) {
            CHECK(c->sources.text(d->span) == "{missing}");
        }
    }
}

TEST_CASE("native GPU use checks the enclosing program and participation",
          "[gpu][gpu-native][diagnostics]") {
    auto check = [](std::string source, std::string code,
                    CompileOptions options = varna_profile()) {
        auto c = compile_source("import gpu\nimport metal\n" + source, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(find(*c, code));
    };
    std::string call = R"(gpu.native(.msl, "{r} = 67u;", participation: .lane, r: out u32))";
    check("func varna() -> u32 { return " + call + " }", "E0210");
    check("func main() -> Int { unsafe { return Int(" + call + ") } }", "E0607");
    auto entry = "@kernel func varna(_ t: gpu.ThreadInfo) { unsafe { _ = " + call + " } }";
    check(entry, "E0604", varna_profile("sm_90"));
    check("func main() -> Int { return Int(metal.simd_sum(1.0)) }", "E0607");
    check(entry, "E0617", varna_profile("metal3.1", true));
    check(R"(import simd
struct Drina { @position var clip: simd.Vector<f32, 4> }
func bursa(_ x: f32) -> f32 {
    unsafe { return gpu.native(.msl, "{r} = {x};", participation: .lane, x: in x, r: out f32) }
}
@kernel func varna(_ t: gpu.ThreadInfo) { _ = bursa(1.0) }
@fragment func izmir(_ t: gpu.FragmentInfo, _ v: Drina) -> f32 { return bursa(v.clip[0]) })",
          "E0603");
    check("@kernel func varna(_ t: gpu.ThreadInfo) { _ = metal.simd_sum(1.0) }", "E0604",
          varna_profile("sm_80"));
    check("@kernel func varna(_ t: gpu.ThreadInfo) { if t.subgroup_lane == 0 { "
          "_ = metal.simd_sum(1.0) } }",
          "E0609");
    check(R"(unsafe func izmir(_ x: f32) -> f32 { return metal.simd_sum(x) }
@kernel func kotor(_ t: gpu.ThreadInfo) {
    if t.subgroup_lane == 0 { unsafe { _ = izmir(1.0) } }
})",
          "E0609");
    check(R"(unsafe func konya(_ x: f32) -> f32 {
    return gpu.native(.msl, "{r} = metal::simd_sum({x});",
                      participation: .subgroup, x: in x, r: out f32)
}
@kernel func kotor(_ t: gpu.ThreadInfo) {
    if t.subgroup_lane == 0 { unsafe { _ = konya(1.0) } }
})",
          "E0609");
}

TEST_CASE("MIR verification rejects invalid GPU native payloads", "[gpu][gpu-native][mir]") {
    auto c = compile_source(ohrid_intrinsics, varna_profile());
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (auto& fn : c->module.functions) {
        for (auto& block : fn.blocks) {
            for (auto& in : block.instructions) {
                if (in.op != mir::Op::GpuNative) {
                    continue;
                }
                auto& payload = fn.gpu_native_blocks.at(in.integer);
                SECTION("missing payload") {
                    in.integer = UINT64_MAX;
                }
                SECTION("dialect") {
                    payload.dialect = cfg::GpuDialect::Ptx;
                }
                SECTION("participation") {
                    payload.participation = cfg::GpuParticipation(67);
                }
                SECTION("operand count") {
                    in.operands.clear();
                }
                SECTION("unbound name") {
                    payload.text = "{r} = {oops};";
                }
                SECTION("scalar type") {
                    fn.locals[in.result.value].type = mir::builtin(mir::Builtin::Bool);
                }
                Diagnostics diagnostics;
                CHECK_FALSE(mir::verify(c->module, diagnostics));
                return;
            }
        }
    }
    FAIL("no native GPU instruction");
}

TEST_CASE("the simulator runs fallback branches for every subgroup tail",
          "[gpu][gpu-native][simulator]") {
    for (auto profile : {Profile::Debug, Profile::Release}) {
        auto options = varna_profile("metal3.1", true);
        options.profile = profile;
        auto c = compile_source(gpu_test::izmir_reductions, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto run = gpu_test::interpret_both(c->module);
        INFO(run.error);
        REQUIRE(run.ok());
        CHECK(run.result == 67);
    }
}

TEST_CASE("GPU calls select exact architecture, backend or portable implementations",
          "[gpu][gpu-target]") {
    struct Case {
        const char* profile;
        uint64_t answer;
    };
    for (auto choice : {Case{"sm_90", 91}, Case{"metal3.1", 195}, Case{"sm_80", 81},
                        Case{"sm_86", 8}, Case{"vulkan1.3", 1}, Case{"metal4.0", 195}}) {
        INFO(choice.profile);
        auto options = varna_profile(choice.profile, true);
        auto c = compile_source(gpu_test::plovdiv_targets, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto run = gpu_test::interpret_both(c->module);
        INFO(run.error);
        REQUIRE(run.ok());
        CHECK(run.result == choice.answer);
    }
}

TEST_CASE("GPU helper selection precedes body checking and uniformity analysis",
          "[gpu][gpu-target]") {
    std::string source = R"(import gpu
import metal
@gpu_target(.cuda) func mostar(_ x: f32) -> f32 { return missing(x) }
@gpu_target(.metal) func mostar(_ x: f32) -> f32 { return metal.simd_sum(x) }
func mostar(_ x: f32) -> f32 { return x }
func skopje(_ x: f32) -> f32 { return mostar(x) }
@kernel func izmir(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<f32>) {
    out.write(t.global_index, skopje(f32(t.subgroup_lane)))
}
)";
    auto metal = compile_source(source, varna_profile());
    INFO(metal->diagnostics.render_text(metal->sources));
    REQUIRE(metal->ok());
    REQUIRE(metal->device);
    auto emitted = msl::emit(metal->module, *metal->device, metal->sources).source;
    CHECK(emitted.find("metal::simd_sum(") != std::string::npos);
    auto cuda = compile_source(source, varna_profile("sm_86"));
    REQUIRE_FALSE(cuda->ok());
    CHECK(cuda->diagnostics.render_text(cuda->sources).find("missing") != std::string::npos);
    auto gated = source.substr(0, source.find("@kernel")) + R"(
@kernel func izmir(_ t: gpu.ThreadInfo) {
    if t.subgroup_lane == 0 { _ = skopje(1.0) }
}
)";
    auto divergent = compile_source(gated, varna_profile());
    REQUIRE(find(*divergent, "E0609"));
    auto portable = compile_source(gated, varna_profile("vulkan1.3"));
    INFO(portable->diagnostics.render_text(portable->sources));
    CHECK(portable->ok());
}

TEST_CASE("GPU variants are local to the declaring module and keep host calls portable",
          "[gpu][gpu-target]") {
    auto options = varna_profile("metal3.2", true);
    options.load_module = [](std::string_view name) {
        if (name == "bosna") {
            ModuleLoadResult library;
            library.files = {{"mostar.yugo", R"(
public func sarajevo(_ value: u32) -> u32 { return value }
public func travnik(_ x: u32) -> u32 { return sarajevo(x) }
)"},
                             {"vitez.yugo", R"(
@gpu_target(.metal)
public func sarajevo(_ n: u32) -> u32 { return n + 66 }
)"}};
            return library;
        }
        return collection_test::library(name);
    };
    auto c = compile_for_host({{"izmir.yugo", R"(import gpu
import bosna
func sarajevo(_ n: u32) -> u32 { return n }
@kernel func ankara(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>) {
    out.write(t.global_index, sarajevo(bosna.travnik(1)))
}
func kotor() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var out = device.buffer<u32>(count: 1)?
    device.run(ankara, grid: (1, 1, 1), group: (1, 1, 1), out.write())?
    return .ok(Int(out.read()[0]))
}
func main() -> Int {
    assert(bosna.travnik(1) == 1)
    switch kotor() {
    case .ok(let n): return n
    case .err(_): return 1
    }
}
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto run = gpu_test::interpret_both(c->module);
    INFO(run.error);
    REQUIRE(run.ok());
    CHECK(run.result == 67);
}

TEST_CASE("GPU variants diagnose bad selectors, signatures and availability",
          "[gpu][gpu-target][diagnostics]") {
    const std::string helper = "func kotor(_ x: u32) -> u32 { return x }\n";
    const std::string metal = "@gpu_target(.metal) " + helper;
    auto check = [](std::string source, std::string code, bool related = false) {
        INFO(source);
        auto c = compile_source("import gpu\nimport core\n" + source, varna_profile());
        INFO(c->diagnostics.render_text(c->sources));
        auto d = find(*c, code);
        REQUIRE(d);
        CHECK(d->span.file);
        CHECK(d->span.end > d->span.begin);
        CHECK_FALSE(find(*c, "E0901"));
        if (related) {
            REQUIRE_FALSE(d->labels.empty());
            CHECK(d->labels[0].span.file);
        }
        CHECK(c->diagnostics.render_json(c->sources).find(code) != std::string::npos);
    };
    for (auto selector :
         {"()", "(.unknown)", "(.metal, architecture: .sm90)", "(.cuda, architecture: .sm75)",
          "(.cuda, arch: .sm80)", "(.cuda, .sm80)", "(.metal) @gpu_target(.cuda)"}) {
        check("@gpu_target" + std::string(selector) + " " + helper, "E0618");
    }
    check("@gpu_target(.metal) @kernel func kotor(_ t: gpu.ThreadInfo) {}", "E0618");
    check("@gpu_target(.metal) func main() {}", "E0618");
    check("struct Mostar { " + metal + "}", "E0618");
    check(metal + metal, "E0619", true);
    check("@gpu_target(.cuda, architecture: .sm80) " + helper +
              "@gpu_target(.cuda, architecture: .sm_80) " + helper,
          "E0619", true);
    for (std::string other : {"func kotor(_ x: i32) -> u32 { return u32(x) }",
                              "func kotor(_ x: u32) -> i32 { return i32(x) }",
                              "func kotor(num x: u32) -> u32 { return x }",
                              "func kotor(_ x: inout u32) -> u32 { return x }",
                              "unsafe func kotor(_ x: u32) -> u32 { return x }",
                              "public func kotor(_ x: u32) -> u32 { return x }"}) {
        check(helper + "@gpu_target(.cuda) " + other, "E0620", true);
    }
    check("func mostar<T: core.Integer>(_ x: T) -> T { return x }\n"
          "@gpu_target(.cuda) func mostar<T: core.Floating>(_ x: T) -> T { return x }",
          "E0620", true);
    check("@gpu_target(.cuda) " + helper +
              "@kernel func izmir(_ t: gpu.ThreadInfo) { _ = kotor(67) }",
          "E0621", true);
    check(metal + "func main() -> Int { return Int(kotor(67)) }", "E0607", true);
    check(helper + helper, "E0202", true);
}

TEST_CASE("a device-only helper keeps its selected callees through a staged wrapper",
          "[gpu][gpu-target]") {
    const auto source = R"(import gpu
import target
func ankara(_ n: u32) -> u32 { return n }
@gpu_target(.metal) func ankara(_ n: u32) -> u32 { return n + 66 }
@gpu_target(.vulkan) func ankara(_ n: u32) -> u32 { return n + 6 }

@gpu_target(.metal)
func varna(_ n: u32) -> u32 {
    const if target.gpu_is_simulator {
        return ankara(n)
    } else {
        let value = ankara(n)
        unsafe {
            return gpu.native(.msl, "{r} = {x};", participation: .lane, x: in value, r: out u32)
        }
    }
}
@gpu_target(.vulkan)
func varna(_ n: u32) -> u32 { return ankara(n) }
func burgas(_ n: u32) -> u32 { return varna(n) }
@kernel func tirana(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>) {
    out.write(t.global_index, burgas(1))
}
func kotor() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var out = device.buffer<u32>(count: 1)?
    device.run(tirana, grid: (1, 1, 1), group: (1, 1, 1), out.write())?
    return .ok(Int(out.read()[0]))
}
func main() -> Int {
    switch kotor() {
    case .ok(let n): return n
    case .err(_): return 1
    }
}
)";
    for (auto profile : {"metal3.1", "vulkan1.3"}) {
        auto c = compile_source(source, varna_profile(profile, true));
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto run = gpu_test::interpret_both(c->module);
        INFO(run.error);
        REQUIRE(run.ok());
        CHECK(run.result == (std::string_view(profile) == "metal3.1" ? 67 : 7));
    }
    auto native = compile_source(source, varna_profile());
    INFO(native->diagnostics.render_text(native->sources));
    REQUIRE(native->ok());
    REQUIRE(native->device);
    auto emitted = msl::emit(native->module, *native->device, native->sources);
    CHECK(emitted.source.find("yugo_native_f") != std::string::npos);
}

TEST_CASE("a host-only compilation keeps the portable implementation", "[gpu][gpu-target]") {
    auto options = varna_profile();
    options.devices.clear();
    options.default_devices = false;
    auto c = compile_source(R"(@gpu_target(.metal)
func ohrid() -> Int { return unknown_on_other_targets() }
func ohrid() -> Int { return 67 }
@gpu_target(.cuda)
func mostar() -> Int { return unknown_on_other_targets() }
func main() -> Int { return ohrid() }
)",
                            options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK_FALSE(c->device);
    auto result = mir::interpret(c->module);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("one GPU build specializes each profile independently", "[gpu][gpu-bundle]") {
    auto options = varna_profile("metal", true);
    options.devices.emplace_back("sm_90");
    options.devices.emplace_back("vulkan");
    options.devices.emplace_back("sm_86");
    for (auto profile : {Profile::Debug, Profile::Release}) {
        options.profile = profile;
        auto c = compile_source(gpu_test::plovdiv_targets, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        REQUIRE(c->options.devices.size() == 4);
        REQUIRE(c->device_variants.size() == 3);
        CHECK(c->device_identity() ==
              "metal3.1/simulator,sm_90/simulator,vulkan1.3/simulator,sm_86/simulator");
        auto edirne = [](const mir::Module& module, uint64_t answer) {
            REQUIRE(module.devices.size() == 1);
            auto result = gpu_test::interpret_both(module);
            INFO(result.error);
            REQUIRE(result.ok());
            CHECK(result.result == answer);
        };
        edirne(c->module, 195);
        edirne(c->device_variants[0].module, 91);
        edirne(c->device_variants[1].module, 1);
        edirne(c->device_variants[2].module, 8);
        DeviceArtifacts images;
        CHECK_FALSE(device_artifacts(*c, GpuLibrary::Source, images));
        CHECK(images.bytes.empty());
        CHECK(images.additional.empty());
        REQUIRE(find(*c, "E0608"));
        CHECK(find(*c, "E0608")->message.find("sm_90") != std::string::npos);

        // A bundle must never be represented as several devices in one MIR module.
        c->module.devices.push_back(c->device_variants[0].module.devices.front());
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(c->module, diagnostics));
        REQUIRE(diagnostics.has_errors());
        CHECK(diagnostics.all().front().message.find("one GPU target") != std::string::npos);
    }
}

TEST_CASE("Metal bundles share kernel indices and preserve per-image code", "[gpu][gpu-bundle]") {
    auto options = varna_profile("metal3.2");
    options.devices.emplace_back("metal4.0");
    options.devices.emplace_back("metal");
    std::string error;
    auto path = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples/gpu_bundle.yugo";
    auto source = read_file(path, error);
    REQUIRE(source);
    auto c = compile_source(*source, options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    DeviceArtifacts images;
    REQUIRE(device_artifacts(*c, GpuLibrary::Source, images));
    REQUIRE(images.additional.size() == 2);
    REQUIRE(images.entries.size() == 2);
    CHECK(images.language == "metal3.2");
    CHECK(images.additional[0].language == "metal4.0");
    CHECK(images.additional[1].language == "metal3.1");
    for (const auto& image : images.additional) {
        CHECK(image.bytes != images.bytes);
        REQUIRE(image.entries.size() == 2);
        CHECK_FALSE(image.sites.empty());
        for (size_t k = 0; k < 2; ++k) {
            CHECK(image.entries[k].symbol == images.entries[k].symbol);
            CHECK(image.entries[k].resources == images.entries[k].resources);
        }
    }
    CHECK(gpu_test::interpret_both(c->module).output == "32\n");
    CHECK(gpu_test::interpret_both(c->device_variants[0].module).output == "40\n");
    CHECK(gpu_test::interpret_both(c->device_variants[1].module).output == "31\n");
#ifdef YUGO_HAS_LLVM
    BackendOptions backend{OutputKind::LLVM, 0, true};
    backend.device = &images;
    auto ir = emit_llvm(c->module, c->sources, c->diagnostics, backend);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(ir.success);
    for (auto symbol :
         {"yugo.gpu.bundle", "_yugo_gpu_bundle_available", "_yugo_gpu_bundle_dispatch",
          "_yugo_gpu_bundle_encode", "metal3.1", "metal3.2", "metal4.0"}) {
        CHECK(ir.bytes.find(symbol) != std::string::npos);
    }
    images.additional[0].entries[0].argument_size += 67;
    auto malformed = emit_llvm(c->module, c->sources, c->diagnostics, backend);
    CHECK_FALSE(malformed.success);
    CHECK(find(*c, "E0622"));
#endif
}

TEST_CASE("CUDA specializes PTX and simulator constants for every bundled profile",
          "[gpu][gpu-bundle]") {
    auto ankara = varna_profile("sm_90");
    ankara.target.triple = "x86_64-linux";
    ankara.target.link_libc = true;
    ankara.devices.emplace_back("cuda");
    ankara.devices.emplace_back("sm_86");
    std::string van;
    auto path = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples/gpu_bundle.yugo";
    auto edirne = read_file(path, van);
    REQUIRE(edirne);
    auto bursa = compile_source(*edirne, ankara);
    INFO(bursa->diagnostics.render_text(bursa->sources));
    REQUIRE(bursa->ok());
    DeviceArtifacts rumeli;
    REQUIRE(device_artifacts(*bursa, GpuLibrary::Source, rumeli));
    REQUIRE(rumeli.additional.size() == 2);
    REQUIRE(rumeli.entries.size() == 2);
    auto mostar = [&](const DeviceImage& image, const mir::Module& module, std::string name) {
        CAPTURE(name);
        CHECK(image.language == name);
        CHECK(image.format == YUGO_GPU_FORMAT_PTX);
        REQUIRE_FALSE(image.bytes.empty());
        CHECK(image.bytes.back() == '\0');
        CHECK(image.bytes.find(".target " + name) != std::string::npos);
        REQUIRE(image.entries.size() == 2);
        CHECK_FALSE(image.sites.empty());
        for (size_t i = 0; i < 2; ++i) {
            CHECK(image.entries[i].symbol == rumeli.entries[i].symbol);
            CHECK(image.entries[i].resources == rumeli.entries[i].resources);
        }
        CHECK(gpu_test::interpret_both(module).output == name.substr(3) + "\n");
    };
    mostar(rumeli, bursa->module, "sm_90");
    mostar(rumeli.additional[0], bursa->device_variants[0].module, "sm_80");
    mostar(rumeli.additional[1], bursa->device_variants[1].module, "sm_86");
#ifdef YUGO_HAS_LLVM
    BackendOptions backend{OutputKind::LLVM, 0, true};
    backend.device = &rumeli;
    SECTION("reject unterminated PTX") {
        rumeli.additional[0].bytes.pop_back();
    }
    SECTION("only cubins can carry fallback PTX") {
        rumeli.additional[0].fallback_ptx = rumeli.additional[0].bytes;
    }
    CHECK_FALSE(emit_llvm(bursa->module, bursa->sources, bursa->diagnostics, backend).success);
    CHECK(find(*bursa, "E0622"));
#endif
}

TEST_CASE("CUDA selection skips incompatible and malformed images", "[gpu][gpu-bundle]") {
    const uint8_t nis[]{67, 67, 0};
    auto izmir = [&](const char* name) {
        return YugoGpuLibrary{YUGO_GPU_LIBRARY_VERSION,
                              YUGO_GPU_FORMAT_PTX,
                              nis,
                              sizeof(nis),
                              0,
                              nullptr,
                              0,
                              nullptr,
                              name};
    };
    YugoGpuLibrary edirne[]{izmir("sm_90"), izmir("sm_80"), izmir("metal3.2"), izmir("sm_86")};
    YugoGpuBundle bursa{YUGO_GPU_BUNDLE_VERSION, 4, edirne};
    CHECK_FALSE(gpu::select_cuda(&bursa, 75));
    CHECK(gpu::select_cuda(&bursa, 80) == &edirne[1]);
    CHECK(gpu::select_cuda(&bursa, 86) == &edirne[3]);
    CHECK(gpu::select_cuda(&bursa, 89) == &edirne[3]);
    CHECK(gpu::select_cuda(&bursa, 90) == &edirne[0]);
    CHECK(gpu::select_cuda(&bursa, 100) == &edirne[0]);
    edirne[0].size = 2;
    CHECK(gpu::select_cuda(&bursa, 90) == &edirne[3]);
    edirne[3].format = YUGO_GPU_FORMAT_SOURCE;
    CHECK(gpu::select_cuda(&bursa, 90) == &edirne[1]);
    edirne[1].site_count = 1;
    CHECK_FALSE(gpu::select_cuda(&bursa, 90));
    edirne[1] = izmir("sm_80");
    bursa.count = YUGO_GPU_MAX_IMAGES + 1;
    CHECK_FALSE(gpu::select_cuda(&bursa, 90));
    CHECK_FALSE(gpu::select_cuda(nullptr, 90));
}

TEST_CASE("Metal selects the best compatible image independent of list order",
          "[gpu][gpu-bundle]") {
    const uint8_t bursa = 67;
    auto image = [&](const char* name) {
        return YugoGpuLibrary{YUGO_GPU_LIBRARY_VERSION,
                              YUGO_GPU_FORMAT_SOURCE,
                              &bursa,
                              1,
                              0,
                              nullptr,
                              0,
                              nullptr,
                              name};
    };
    YugoGpuLibrary images[]{image("metal3.2"), image("sm_90"), image("metal4.0"),
                            image("metal3.1")};
    images[2].format = YUGO_GPU_FORMAT_METALLIB;
    YugoGpuBundle bundle{YUGO_GPU_BUNDLE_VERSION, 4, images};
    CHECK(gpu::select_metal(&bundle, 40) == &images[2]);
    CHECK(gpu::select_metal(&bundle, 32) == &images[0]);
    CHECK(gpu::select_metal(&bundle, 31) == &images[3]);
    CHECK_FALSE(gpu::select_metal(&bundle, 30));
    bundle.count = 3;
    CHECK_FALSE(gpu::select_metal(&bundle, 31));
    images[2].version = 0;
    CHECK(gpu::select_metal(&bundle, 40) == &images[0]);
    images[0].bytes = nullptr;
    CHECK_FALSE(gpu::select_metal(&bundle, 40));
    bundle.count = YUGO_GPU_MAX_IMAGES + 1;
    CHECK_FALSE(gpu::select_metal(&bundle, 40));
    bundle.count = 1;
    bundle.version = 0;
    CHECK_FALSE(gpu::select_metal(&bundle, 40));
    CHECK_FALSE(gpu::select_metal(nullptr, 40));
}

TEST_CASE("GPU builds diagnose changes to the shared host ABI and secondary profile errors",
          "[gpu][gpu-bundle][diagnostics]") {
    auto options = varna_profile();
    options.devices.emplace_back("metal3.2");
    auto c = compile_source(R"(import gpu
import target
struct Bursa { let a: [u32; target.gpu_metal_version] }
@kernel
func izmir(_ t: gpu.ThreadInfo, _ x: ReadSpan<Bursa>, _ out: gpu.GridWrite<u32>) {
    out.write(t.global_index, x[0].a[0])
}
func main() {}
)",
                            options);
    auto diagnostic = find(*c, "E0622");
    REQUIRE(diagnostic);
    CHECK(c->sources.text(diagnostic->span) == "izmir");
    CHECK(diagnostic->message.find("metal3.1 and metal3.2") != std::string::npos);

    options.devices.back() = DeviceTarget("sm_90");
    auto other = compile_source(R"(import gpu
@gpu_target(.metal) func kotor() -> u32 { return 67 }
@gpu_target(.cuda) func kotor() -> u32 { return missing_izmir() }
@kernel func ankara(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>) {
    out.write(t.global_index, kotor())
}
func main() {}
)",
                                options);
    REQUIRE_FALSE(other->ok());
    CHECK(other->diagnostics.render_json(other->sources).find("sm_90") != std::string::npos);
    CHECK(other->diagnostics.render_text(other->sources).find("missing_izmir") !=
          std::string::npos);
    CHECK_FALSE(find(*other, "E0901"));
}

TEST_CASE("a shared GPU source map rejects a changing module loader", "[gpu][gpu-bundle]") {
    auto options = varna_profile();
    options.devices.emplace_back("metal3.2");
    unsigned loads = 0;
    options.load_module = [&](std::string_view name) {
        if (name == "bosna") {
            ModuleLoadResult result;
            result.files = {{"mostar.yugo",
                             ++loads == 1 ? "public const izmir = 67" : "public const izmir = 68"}};
            return result;
        }
        return collection_test::library(name);
    };
    auto c = compile({{"kotor.yugo", "import bosna\nfunc main() -> Int { return bosna.izmir }"}},
                     options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(find(*c, "E0622"));
    CHECK(loads == 2);
    std::atomic<bool> cancelled{true};
    options.cancel = &cancelled;
    CHECK(compile({{"kotor.yugo", "func main() {}"}}, options)->cancelled);
}

TEST_CASE("the driver parses profile lists and rejects ambiguous outputs",
          "[gpu][gpu-bundle][driver]") {
    TempDirectory sarajevo;
    auto path = sarajevo.path() / "mostar.yugo";
    std::string error;
    REQUIRE(write_file(path, gpu_test::plovdiv_targets, error));
    auto check = [&](std::string profiles, std::string action, int expected, std::string message) {
        std::ostringstream out, err;
        std::vector<std::string> args{"--target=arm64-macos", "--gpu-target=" + profiles, action,
                                      "--diagnostics=json", path.string()};
        auto result = run_driver(args, out, err);
        INFO(err.str());
        CHECK(result == expected);
        CHECK(err.str().find(message) != std::string::npos);
    };
    check("sm_90, metal, vulkan", "--interpret", 91, "");
    check("metal3.2,sm_86", "--check", 0, "");
    check("metal,metal3.1", "--check", 1, "duplicate GPU profile");
    check("cuda,sm_80", "--check", 1, "duplicate GPU profile");
    check("metal,none", "--check", 1, "E0608");
    check("metal,", "--check", 1, "E0608");
    check("metal,metal3.2", "--emit-msl", 1, "one GPU profile");
}
