#ifndef YUGO_TEST_GPU_INTRINSICS_H
#define YUGO_TEST_GPU_INTRINSICS_H

namespace yugo::gpu_test {
// Both main and the kernel pass through the same generic wrapper. A host call must
// keep the portable body even when the GPU implementation is arithmetic-only.
inline constexpr const char* plovdiv_targets = R"(import core
import gpu

@gpu_target(.cuda, architecture: .sm90)
func izmir(_ x: u32) -> u32 { return x + 90 }
@gpu_target(.metal)
func izmir(_ x: u32) -> u32 { return x + 67 }
func izmir(_ x: u32) -> u32 { return x }
@gpu_target(.cuda)
func izmir(_ x: u32) -> u32 { return x + 7 }
@gpu_target(.cuda, architecture: .sm80)
func izmir(_ x: u32) -> u32 { return x + 80 }

func mostar<T: core.Integer>(_ x: T) -> T { return x }
@gpu_target(.metal)
func mostar<U: core.Integer>(_ value: U) -> U { return core.reverse_bits(value) }

func edirne<T: core.Integer>(_ x: T) -> u32 {
    return izmir(u32(mostar(x)))
}
@kernel func plovdiv(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>) {
    out.write(t.global_index, edirne(u8(1)))
}
func sarajevo() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var results = device.buffer<u32>(count: 67)?
    device.run(plovdiv, grid: (67, 1, 1), group: (32, 1, 1), results.write())?
    return .ok(Int(results.read()[66]))
}
func main() -> Int {
    assert(edirne(u8(1)) == 1)
    switch sarajevo() {
    case .ok(let status): return status
    case .err(_): return 2
    }
}
)";
inline constexpr const char* izmir_reductions = R"(import core
import gpu
import metal
import target

func edirne(_ step: inout u32) -> u32 {
    step += 1
    return step
}
func ankara() -> u32 {
    const if target.gpu_is_simulator {
        return 12
    } else {
        var index: u32 = 0
        unsafe {
            return gpu.native(.msl, """
                uint tens = {a} * 9u + {a};
                {result} = tens + {b};
                """, participation: .lane, a: in edirne(&index), result: out u32, b: in edirne(&index))
        }
    }
}
func edirne_signed(_ x: i32) -> i32 {
    const if target.gpu_is_simulator {
        return -x
    } else {
        unsafe {
            return gpu.native(.msl, "{r} = -{x};", participation: .lane, x: in x, r: out i32)
        }
    }
}
func mostar(_ x: f32) -> f32 {
    const if target.gpu_is_simulator {
        return gpu.subgroup_sum(x)
    } else {
        unsafe {
            return gpu.native(.msl, "{r} = metal::simd_sum({x});",
                              participation: .subgroup, x: in x, r: out f32)
        }
    }
}
@kernel func izmir(_ t: gpu.ThreadInfo, _ results: gpu.GridWrite<u32>) {
    let n = t.subgroup_lane + 1
    let v = f32(n)
    let fixed = gpu.subgroup_sum(v)
    let direct = metal.simd_sum(v)
    let inline_sum = mostar(v)
    let total = gpu.subgroup_sum(n)
    let high = gpu.subgroup_max(v)
    let low = gpu.subgroup_min(v)
    let last = core.reverse_bits(core.reverse_bits(n))
    let expected = f32(total)
    assert(direct == expected && fixed == expected && inline_sum == expected)
    assert(low == 1.0 && high * (high + 1.0) == 2.0 * expected)
    assert(last == n && ankara() == 12 && edirne_signed(i32(n)) == -i32(n))
    results.write(t.global_index, total)
}
func bursa() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var data = device.buffer<u32>(count: 67)?
    for count in 33..<65 {
        device.run(izmir, grid: (count, 1, 1), group: (64, 1, 1), data.write())?
        let view = data.read()
        for i in 0..<count {
            var lanes = 32
            if i >= 32 { lanes = count - 32 }
            assert(view[i] == u32(lanes * (lanes + 1) / 2))
        }
    }
    return .ok(67)
}
func main() -> Int {
    switch bursa() {
    case .ok(let code): return code
    case .err(_): return 1
    }
}
)";
} // namespace yugo::gpu_test
#endif
