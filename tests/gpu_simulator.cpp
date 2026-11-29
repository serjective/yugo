#include "gpu_support.h"
#include "yugo/msl.h"

using namespace yugo;
using gpu_test::compile_source;
using gpu_test::simulate;

namespace {
mir::Interpretation interpret_source(const std::string& source, Profile profile = Profile::Debug) {
    CompileOptions options;
    options.profile = profile;
    auto compilation = compile_source(source, options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    return gpu_test::interpret_both(compilation->module);
}
}

TEST_CASE("the simulator runs a kernel once per grid thread", "[gpu][simulator]") {
    simulate(R"(import gpu
@kernel
func sarajevo_saxpy(_ t: gpu.ThreadInfo, _ a: f32, _ x: ReadSpan<f32>, _ y: gpu.GridWrite<f32>) {
    let i = t.global_index
    guard Int(i.value) < x.count else { return }
    y.write(i, a * x[i.value] + y.read(i))
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var xs = device.buffer<f32>(count: 100)?
    var ys = device.buffer<f32>(count: 100)?
    let w = xs.write()
    for i in 0..<100 { w[i] = f32(i) }
    let v = ys.write()
    for i in 0..<100 { v[i] = 1.0 }
    // 100 threads in groups of 32: the last group is partial.
    device.run(sarajevo_saxpy, grid: (100, 1, 1), group: (32, 1, 1), (2.0, xs.read(), ys.write()))?
    let r = ys.read()
    for i in 0..<100 { assert(r[i] == 2.0 * f32(i) + 1.0) }
    return .ok(Int(r[33]))
}
func main() -> Int { switch mostar() { case .ok(let v): return v case .err(_): return 1 } }
)");
}

TEST_CASE("simulated threads see their grid, group and index", "[gpu][simulator]") {
    simulate(R"(import gpu
struct Konak { let x: u32; let y: u32; let lx: u32; let ly: u32; let gx: u32; let gy: u32 }
@kernel
func plovdiv(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<Konak>) {
    assert(t.grid_size.x == 5 && t.grid_size.y == 3 && t.grid_size.z == 1)
    assert(t.group_size.x == 2 && t.group_size.y == 2)
    assert(t.global_index.value == t.position.x + 5 * t.position.y)
    assert(t.position.x == t.group_position.x * 2 + t.local_position.x)
    out.write(t.global_index, Konak(x: t.position.x, y: t.position.y, lx: t.local_position.x,
                                   ly: t.local_position.y, gx: t.group_position.x,
                                   gy: t.group_position.y))
}
func varna() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var cells = device.buffer<Konak>(count: 15)?
    device.run(plovdiv, grid: (5, 3, 1), group: (2, 2, 1), cells.write())?
    let r = cells.read()
    var seen = 0
    for i in 0..<15 {
        assert(Int(r[i].x) == i % 5 && Int(r[i].y) == i / 5)
        assert(r[i].lx == r[i].x % 2 && r[i].gy == r[i].y / 2)
        seen += 1
    }
    return .ok(seen + 52)
}
func main() -> Int { switch varna() { case .ok(let v): return v case .err(_): return 1 } }
)");
}

TEST_CASE("kernels use core generics, closures, enums and helpers", "[gpu][simulator]") {
    simulate(R"(import core
import gpu
struct Tirana { let weight: i32; let bias: i32 }
func pick(_ value: Optional<i32>, or fallback: i32) -> i32 {
    switch value { case .some(let v): return v case .none: return fallback }
}
func total<F: Call<(i32) -> i32>>(_ values: ReadSpan<i32>, _ map: borrowing F) -> i32 {
    var sum: i32 = 0
    for i in 0..<values.count { sum = sum &+ map(values[i]) }
    return sum
}
@kernel
func zadar(_ t: gpu.ThreadInfo, _ p: Tirana, _ x: ReadSpan<i32>, _ y: gpu.GridWrite<i32>) {
    let i = Int(t.global_index.value)
    let found: Optional<i32> = if i < x.count { .some(x[i]) } else { .none }
    let summed = total(x, { [scale = p.weight] (v: i32) -> i32 in return v * scale })
    y.write(t.global_index, pick(found, or: -1) + summed + p.bias)
}
func split() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var xs = device.buffer<i32>(count: 4)?
    var ys = device.buffer<i32>(count: 6)?
    let w = xs.write()
    for i in 0..<4 { w[i] = i32(i + 1) }
    device.run(zadar, grid: (6, 1, 1), group: (4, 1, 1), (Tirana(weight: 2, bias: 7), xs.read(), ys.write()))?
    let r = ys.read()
    // sum = 2 * (1 + 2 + 3 + 4) = 20
    assert(r[0] == 1 + 20 + 7 && r[3] == 4 + 20 + 7 && r[5] == -1 + 20 + 7)
    return .ok(Int(r[5]) + 41)
}
func main() -> Int { switch split() { case .ok(let v): return v case .err(_): return 1 } }
)");
}

TEST_CASE("dispatch reports invalid grids and host memory", "[gpu][simulator]") {
    simulate(R"(import core
import gpu
@kernel
func bitola(_ t: gpu.ThreadInfo, _ x: ReadSpan<Int>, _ y: gpu.GridWrite<Int>) {
    y.write(t.global_index, x[t.global_index.value])
}
func code(_ result: Result<(), gpu.Error>) -> Int {
    switch result {
    case .ok(_): return 0
    case .err(let e):
        switch e {
        case .unavailable: return 1
        case .out_of_memory: return 2
        case .invalid_grid: return 3
        case .not_device_memory: return 4
        case .execution_failed: return 5
        }
    }
}
func edirne() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let xs = device.buffer<Int>(count: 8)?
    var ys = device.buffer<Int>(count: 8)?
    let local = [1, 2, 3]
    assert(code(device.run(bitola, grid: (3, 1, 1), group: (4, 1, 1), (core.read_span(local), ys.write()))) == 4)
    assert(code(device.run(bitola, grid: (3, 1, 1), group: (0, 1, 1), (xs.read(), ys.write()))) == 3)
    assert(code(device.run(bitola, grid: (3, 1, 1), group: (2048, 1, 1), (xs.read(), ys.write()))) == 3)
    assert(code(device.run(bitola, grid: (3, 1, 1), group: (64, 32, 1), (xs.read(), ys.write()))) == 3)
    assert(code(device.run(bitola, grid: (-1, 1, 1), group: (1, 1, 1), (xs.read(), ys.write()))) == 3)
    // An empty grid runs nothing and succeeds.
    assert(code(device.run(bitola, grid: (0, 1, 1), group: (8, 1, 1), (xs.read(), ys.write()))) == 0)
    // Zero-element buffers still have an address.
    var empty = device.buffer<Int>(count: 0)?
    assert(empty.count() == 0 && empty.write().count == 0)
    assert(code(device.run(bitola, grid: (0, 1, 1), group: (1, 1, 1), (empty.read(), ys.write()))) == 0)
    switch device.buffer<Int>(count: -1) { case .err(let e): assert(e == .invalid_grid) case .ok(_): assert(false) }
    return .ok(67)
}
func main() -> Int { switch edirne() { case .ok(let v): return v case .err(_): return 1 } }
)");
}

TEST_CASE("simulated GPU traps name the thread", "[gpu][simulator][diagnostics]") {
    auto bounds = interpret_source(R"(import gpu
@kernel
func bitola(_ t: gpu.ThreadInfo, _ x: ReadSpan<Int>, _ y: gpu.GridWrite<Int>) {
    y.write(t.global_index, x[t.global_index.value + 60])
}
func edirne() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let xs = device.buffer<Int>(count: 67)?
    var ys = device.buffer<Int>(count: 67)?
    device.run(bitola, grid: (67, 1, 1), group: (8, 1, 1), (xs.read(), ys.write()))?
    return .ok(0)
}
func main() -> Int { switch edirne() { case .ok(let v): return v case .err(_): return 1 } }
)");
    CHECK_FALSE(bounds.ok());
    CHECK(bounds.code == "R0001");
    CHECK(bounds.error == "span index out of bounds (GPU thread (7, 0, 0))");
    auto overflow = R"(import gpu
@kernel
func ankara(_ t: gpu.ThreadInfo, _ base: Int, _ y: gpu.GridWrite<Int>) {
    y.write(t.global_index, base + Int(t.global_index.value))
}
func edirne() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var ys = device.buffer<Int>(count: 4)?
    device.run(ankara, grid: (4, 2, 1), group: (4, 1, 1), (9223372036854775806, ys.write()))?
    return .ok(67)
}
func main() -> Int { switch edirne() { case .ok(let v): return v case .err(_): return 1 } }
)";
    auto debug = interpret_source(overflow, Profile::Debug);
    CHECK(debug.error.find("overflow") != std::string::npos);
    CHECK(debug.error.ends_with("(GPU thread (2, 0, 0))"));
    auto release = interpret_source(overflow, Profile::Release);
    CHECK(release.error == "span index out of bounds (GPU thread (0, 1, 0))");
}

TEST_CASE("simulated threads see dense local indices and subgroups in partial groups",
          "[gpu][simulator]") {
    simulate(R"(import gpu
struct Han { let local: u32; let lane: u32; let subgroup: u32; let width: u32 }
@kernel
func trabzon(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<Han>) {
    // The group's extent clipped at the grid's edge.
    let ex = if t.group_position.x * t.group_size.x + t.group_size.x > t.grid_size.x {
        t.grid_size.x - t.group_position.x * t.group_size.x } else { t.group_size.x }
    let ey = if t.group_position.y * t.group_size.y + t.group_size.y > t.grid_size.y {
        t.grid_size.y - t.group_position.y * t.group_size.y } else { t.group_size.y }
    let local = t.local_position.x + ex * (t.local_position.y + ey * t.local_position.z)
    assert(t.local_index.value == local)
    assert(t.subgroup_size == 32 && t.subgroup_lane == local % 32 && t.subgroup_index == local / 32)
    out.write(t.global_index, Han(local: t.local_index.value, lane: t.subgroup_lane,
                                 subgroup: t.subgroup_index, width: t.subgroup_size))
}
func samsun() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var cells = device.buffer<Han>(count: 70)?
    device.run(trabzon, grid: (70, 1, 1), group: (64, 1, 1), cells.write())?
    let r = cells.read()
    assert(r[63].local == 63 && r[63].lane == 31 && r[63].subgroup == 1)
    assert(r[69].local == 5 && r[69].lane == 5 && r[69].subgroup == 0)
    var grid = device.buffer<Han>(count: 35)?
    device.run(trabzon, grid: (7, 5, 1), group: (4, 4, 1), grid.write())?
    let g = grid.read()
    // (5, 1) is in a 3-wide clipped group: 1 + 3 * 1.
    assert(g[5 + 7 * 1].local == 4 && g[6 + 7 * 4].local == 2)
    return .ok(67)
}
func main() -> Int { switch samsun() { case .ok(let v): return v case .err(_): return 1 } }
)");
}

namespace {
mir::Interpretation race(int mode) {
    return interpret_source(R"(import gpu
@kernel
func kayseri(_ t: gpu.ThreadInfo, _ mode: Int, _ y: gpu.UnsafeGridWrite<i32>) {
    let i = Int(t.global_index.value)
    unsafe {
        if mode == 0 { y.write(y.count() - 1 - i, i32(i)) }
        if mode == 1 { y.write(0, i32(i)) }
        if mode == 2 && i == 1 { y.write(5, 67) }
        if mode == 2 && i == 3 { let _ = y.read(5) }
        if mode == 3 && i == 1 { let _ = y.read(5) }
        if mode == 3 && i == 3 { y.write(5, 67) }
        if mode == 4 { let _ = y.read(5) }
    }
}
func sivas(_ mode: Int) -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var ys = device.buffer<i32>(count: 8)?
    device.run(kayseri, grid: (8, 1, 1), group: (4, 1, 1), (mode, ys.write()))?
    let r = ys.read()
    assert(mode != 0 || (r[0] == 7 && r[7] == 0))
    return .ok(67)
}
func main() -> Int { switch sivas()" +
                            std::to_string(mode) +
                            R"() { case .ok(let v): return v case .err(_): return 1 } }
)");
}
}

TEST_CASE("atomic spans combine updates from every thread", "[gpu][simulator]") {
    simulate(std::string(gpu_test::atomics_program) +
             "func main() -> Int { switch manisa() { case .ok(let v): return v case .err(_): "
             "return 1 } }\n");
}

TEST_CASE("the simulator reports data races naming both threads", "[gpu][simulator][diagnostics]") {
    CHECK(race(0).ok());
    CHECK(race(4).ok());
    auto written = race(1);
    CHECK(written.error == "data race on GPU buffer memory with GPU thread (0, 0, 0), which "
                           "wrote it in this dispatch (GPU thread (1, 0, 0))");
    CHECK(race(2).error == "data race on GPU buffer memory with GPU thread (1, 0, 0), which "
                           "wrote it in this dispatch (GPU thread (3, 0, 0))");
    CHECK(race(3).error == "data race on GPU buffer memory with GPU thread (1, 0, 0), which "
                           "read it in this dispatch (GPU thread (3, 0, 0))");
}

TEST_CASE("group memory phases and group atomics combine a group's threads",
          "[gpu][simulator][group]") {
    simulate(std::string(gpu_test::group_program) +
             "func main() -> Int { switch manisa() { case .ok(let v): return v case .err(_): "
             "return 1 } }\n");
}

TEST_CASE("group memory bounds the group and starts zeroed", "[gpu][simulator][group]") {
    simulate(R"(import gpu
@kernel
func bursa(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>, _ scratch: gpu.GroupWrite<u32, 8>) {
    // Slots past the group's threads were never written: zero in every group.
    let before = scratch.read(t.local_index)
    scratch.write(t.local_index, t.global_index.value + 1)
    let r = gpu.barrier(consume scratch)
    out.write(t.global_index, before * 1000 + r.read(7))
}
func code(_ result: Result<(), gpu.Error>) -> Int {
    switch result { case .ok(_): return 0 case .err(let e): return if e == .invalid_grid { 3 } else { 9 } }
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var ys = device.buffer<u32>(count: 12)?
    // Groups of more than 8 threads would overflow the group memory.
    assert(code(device.run(bursa, grid: (12, 1, 1), group: (16, 1, 1), ys.write())) == 3)
    assert(code(device.run(bursa, grid: (12, 1, 1), group: (3, 3, 1), ys.write())) == 3)
    assert(code(device.run(bursa, grid: (12, 1, 1), group: (6, 1, 1), ys.write())) == 0)
    let r = ys.read()
    // Groups of 6: slot 7 stays zero; reads before writing see zero.
    for i in 0..<12 { assert(r[i] == 0) }
    assert(code(device.run(bursa, grid: (12, 1, 1), group: (8, 1, 1), ys.write())) == 0)
    // The second group (threads 8..11) has 4 threads: slot 7 is zero there too.
    assert(ys.read()[0] == 8 && ys.read()[9] == 0)
    return .ok(67)
}
func main() -> Int { switch mostar() { case .ok(let v): return v case .err(_): return 1 } }
)");
}

namespace {
mir::Interpretation unsafe_group(int mode) {
    return interpret_source(R"(import gpu
@kernel
func izmit(_ t: gpu.ThreadInfo, _ mode: Int, _ out: gpu.GridWrite<i32>,
           _ shared: gpu.UnsafeGroupMemory<i32, 4>) {
    let me = Int(t.local_index.value)
    unsafe {
        if mode <= 1 {
            shared.write(me, i32(me) + 1)
            if mode == 0 { gpu.group_barrier() }
            out.write(t.global_index, shared.read((me + 1) % 4))
        }
        if mode == 2 && me == 0 { gpu.group_barrier() }
        if mode == 3 { if me % 2 == 0 { gpu.group_barrier() } else { gpu.group_barrier() } }
        if mode == 4 && me != 0 { gpu.group_barrier() }
    }
}
func sivas(_ mode: Int) -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var ys = device.buffer<i32>(count: 8)?
    device.run(izmit, grid: (8, 1, 1), group: (4, 1, 1), (mode, ys.write()))?
    assert(mode != 0 || (ys.read()[0] == 2 && ys.read()[7] == 1))
    return .ok(67)
}
func main() -> Int { switch sivas()" +
                            std::to_string(mode) +
                            R"() { case .ok(let v): return v case .err(_): return 1 } }
)");
}
}

TEST_CASE("unsafe group memory races and mismatched barriers trap in the simulator",
          "[gpu][simulator][group][diagnostics]") {
    auto synchronized = unsafe_group(0);
    INFO(synchronized.error);
    CHECK(synchronized.ok());
    CHECK(unsafe_group(1).error == "data race on group memory with GPU thread (0, 0, 0), which "
                                   "read it since the last barrier (GPU thread (1, 0, 0))");
    CHECK(unsafe_group(2).error == "GPU thread finished while other threads of its group wait at "
                                   "a barrier (GPU thread (1, 0, 0))");
    CHECK(unsafe_group(3).error == "threads of a group reached different barriers: GPU thread "
                                   "(0, 0, 0) waits at another one (GPU thread (1, 0, 0))");
    CHECK(unsafe_group(4).error == "GPU thread (0, 0, 0) of this group finished without "
                                   "reaching this barrier (GPU thread (1, 0, 0))");
}

TEST_CASE("subgroup operations combine a subgroup's lanes deterministically",
          "[gpu][simulator][subgroup]") {
    simulate(std::string(gpu_test::subgroup_program) +
             "func main() -> Int { switch mostar() { case .ok(let v): return v case .err(_): "
             "return 1 } }\n");
}

namespace {
mir::Interpretation subgroup_case(const std::string& body, Profile profile = Profile::Debug) {
    return interpret_source(R"(import builtin
import gpu
unsafe func rawSum(_ v: i32) -> i32 { return builtin.raw_gpu_subgroup<i32>(0, v, 0) }
@kernel
func sinop(_ t: gpu.ThreadInfo, _ x: ReadSpan<f32>, _ out: gpu.GridWrite<f32>) {
    let lane = t.subgroup_lane
    let i = Int(t.global_index.value)
)" + body + R"(
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var xs = device.buffer<f32>(count: 40)?
    var ys = device.buffer<f32>(count: 40)?
    let w = xs.write()
    for i in 0..<40 { w[i] = f32(i) }
    device.run(sinop, grid: (40, 1, 1), group: (40, 1, 1), (xs.read(), ys.write()))?
    return .ok(67)
}
func main() -> Int { switch mostar() { case .ok(let v): return v case .err(_): return 1 } }
)",
                            profile);
}
}

TEST_CASE("subgroup operations trap like the GPU", "[gpu][simulator][subgroup][diagnostics]") {
    CHECK(subgroup_case("let v: f32 = if i == 7 { 0.0 / 0.0 } else { x[i] }\n"
                        "let m = gpu.subgroup_min(v)\n// Only the first subgroup has the "
                        "NaN.\nassert(i >= 32 || m != m)\n"
                        "assert(i < 32 || m == 32.0)\nout.write(t.global_index, m)")
              .ok());
    auto overflow = subgroup_case("let big: i32 = 2147483000\nlet s = "
                                  "gpu.subgroup_sum(big)\nout.write(t.global_index, f32(s))");
    CHECK(overflow.error.starts_with("integer overflow (GPU thread ("));
    auto wrapped = subgroup_case("let big: i32 = 2147483000\nlet s = "
                                 "gpu.subgroup_sum(big)\nout.write(t.global_index, f32(s))",
                                 Profile::Release);
    INFO(wrapped.error);
    CHECK(wrapped.ok());
    CHECK(subgroup_case("let v = gpu.subgroup_shuffle(x[i], lane: 9)\nout.write(t.global_index, v)")
              .error == "subgroup lane out of range (GPU thread (39, 0, 0))");
    CHECK(subgroup_case("if lane == 0 { unsafe { let _ = rawSum(1) } }").error ==
          "GPU thread finished while other threads of its subgroup wait at a subgroup operation "
          "(GPU thread (1, 0, 0))");
    CHECK(subgroup_case("if lane % 2 == 0 { unsafe { let _ = rawSum(1) } } else { unsafe { let _ = "
                        "rawSum(2) } }")
              .error.starts_with("threads of a subgroup reached different subgroup operations"));
}

TEST_CASE("generic kernels run per instance", "[gpu][simulator][generic]") {
    simulate(std::string(gpu_test::generic_program) +
             "func main() -> Int { switch mostar() { case .ok(let v): return v case .err(_): "
             "return 1 } }\n");
}

TEST_CASE("gpu collectives sum, scan and count like the CPU", "[gpu][simulator][collectives]") {
    auto compilation = compile_source(std::string(gpu_test::collectives_program) +
                                      "func main() -> Int { switch mostar() { case .ok(let v): "
                                      "return v case .err(_): return 1 } }\n");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    mir::InterpretOptions options;
    options.steps = 200000000;
    auto result = mir::interpret(compilation->module, options);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("grid chunks give each thread its own elements", "[gpu][simulator]") {
    simulate(std::string(gpu_test::chunks_program) +
             "func main() -> Int { switch mostar() { case .ok(let v): return v case .err(_): "
             "return 1 } }\n");
}

TEST_CASE("batches run dependent kernels after their encoder returns", "[gpu][simulator][batch]") {
    simulate(std::string(gpu_test::batches_program) +
             "func main() -> Int { switch mostar() { case .ok(let v): return v case .err(_): "
             "return 1 } }\n");
}

TEST_CASE("a trapping batch reports at its submission in the simulator",
          "[gpu][simulator][batch][diagnostics]") {
    auto result = interpret_source(R"(import gpu
@kernel
func bitola(_ t: gpu.ThreadInfo, _ x: ReadSpan<Int>, _ y: gpu.GridWrite<Int>) {
    y.write(t.global_index, x[t.global_index.value + 60])
}
func edirne() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let xs = device.buffer<Int>(count: 67)?
    var ys = device.buffer<Int>(count: 67)?
    let p = device.submit({ [x = borrow xs, y = inout ys] consuming (batch: inout gpu.Batch) -> Void in
        batch.run(bitola, grid: (7, 1, 1), group: (8, 1, 1), (x.pointee.read(), y.pointee.write()))
        batch.run(bitola, grid: (67, 1, 1), group: (8, 1, 1), (x.pointee.read(), y.pointee.write()))
    })
    print(1)
    gpu.wait(consume p)?
    return .ok(0)
}
func main() -> Int { switch edirne() { case .ok(let v): return v case .err(_): return 1 } }
)");
    CHECK_FALSE(result.ok());
    CHECK(result.error == "span index out of bounds (GPU thread (7, 0, 0))");
    CHECK(result.output.empty());
}

TEST_CASE("batched buffers released early stay alive until the batch runs",
          "[gpu][simulator][batch]") {
    // Without borrow checking (E0610 off), a closure-local buffer dies before its dispatches
    // run; the simulator keeps it until then, as the Metal runtime retains it.
    CompileOptions options;
    options.borrow_check = false;
    auto compilation = compile_source(R"(import gpu
@kernel
func ohrid(_ t: gpu.ThreadInfo, _ x: ReadSpan<f32>, _ y: gpu.GridWrite<f32>) {
    let i = t.global_index
    if Int(i.value) < y.count() { y.write(i, x[Int(i.value)] + 67.0) }
}
func edirne() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var ys = device.buffer<f32>(count: 4)?
    let p = device.submit({ [y = inout ys, d = device] consuming (batch: inout gpu.Batch) -> Void in
        switch d.buffer<f32>(count: 4) {
        case .ok(var local):
            batch.run(ohrid, grid: (4, 1, 1), group: (4, 1, 1), (y.pointee.read(), local.write()))
            batch.run(ohrid, grid: (4, 1, 1), group: (4, 1, 1), (local.read(), y.pointee.write()))
        case .err(_): return
        }
    })
    gpu.wait(consume p)?
    return .ok(Int(ys.read()[2]) - 67)
}
func main() -> Int { switch edirne() { case .ok(let v): return v case .err(_): return 1 } }
)",
                                      options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    auto result = gpu_test::interpret_both(compilation->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("simulated submissions are awaited from every executor",
          "[gpu][simulator][batch][async]") {
    simulate(std::string(gpu_test::tasks_program) +
             "func main() -> Int { switch tasks(16) { case .ok(let v): return v case .err(_): "
             "return 1 } }\n");
}

TEST_CASE("associated constants specialize before GPU simulation",
          "[associated-constants][gpu][simulator]") {
    simulate(gpu_test::associated_constants_program);
}

TEST_CASE("GPU kernels destructure record and vector patterns and assign tuple lanes",
          "[patterns][gpu][simulator]") {
    const auto source = R"(import gpu
import simd
struct Mostar { let prvi: i32; let drugi: i32 }
enum Oblik { case par(prvi: i32, drugi: i32) }
@kernel func nis(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<i32>) {
    let Mostar(drugi: kotor, prvi: ankara) = Mostar(prvi: 30, drugi: 37)
    var izmir: simd.Vector<i32, 2> = [0, 0]
    (izmir.x, izmir.y) = (ankara, kotor)
    let simd.Vector(lanes: sarajevo) = izmir
    switch Oblik.par(prvi: sarajevo[0], drugi: sarajevo[1]) {
    case .par(drugi: let sofia, prvi: let edirne): out.write(t.global_index, sofia + edirne)
    }
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var out = device.buffer<i32>(count: 1)?
    device.run(nis, grid: (1, 1, 1), group: (1, 1, 1), out.write())?
    return .ok(Int(out.read()[0]))
}
func main() -> Int { switch mostar() { case .ok(let nis): return nis; case .err(_): return 0 } }
)";
    simulate(source);
    auto c = compile_source(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    REQUIRE(c->device);
    auto output = msl::emit(c->module, *c->device, c->sources);
    CHECK(output.source.find("kernel void") != std::string::npos);
}
