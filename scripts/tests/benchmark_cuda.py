#!/usr/bin/env python3
"""Measure Linux CUDA compilation, first dispatch and repeated blocking dispatches."""

import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
WORKLOADS = {
    "reduce": ("device.run(ankara_group_sums,", None),
    "gemm": ("device.run(istanbul_product,", 256),
    "attention": ("run<tile.PreciseExp>(", 128),
}
CLOCK = """
func trakya_clock() -> i64 uses system.Clock {
    switch system.Clock.monotonic() {
    case .ok(let t): return t.seconds * 1000000000 + t.nanoseconds
    case .err(_): return 0
    }
}
"""


def instrument(name, repeats, gemm_size=None):
    """Time only the synchronous call. Keep the example's result checks outside it."""
    text = (ROOT / "examples" / f"gpu_{name}.yugo").read_text()
    host = "func istanbul() -> Result<Int, gpu.Error>"
    if text.count(host) != 1:
        raise ValueError(f"Unexpected host function in {name}")
    text = text.replace(host, host + " uses system.Clock")
    call, size = WORKLOADS[name]
    if gemm_size is not None:
        size = gemm_size
    if size:
        if text.count("const size = 32") != 1:
            raise ValueError(f"Unexpected problem size in {name}")
        text = text.replace("const size = 32", f"const size = {size}")
    if text.count(call) != 1:
        raise ValueError(f"Expected a single {call} in {name}")
    start = text.index(call)
    end = text.index(")?", start) + 2
    timed = f"""var edirne: [i64; {repeats + 1}] = [0; {repeats + 1}]
        for nis in 0..<{repeats + 1} {{
            let izmit = trakya_clock()
            {text[start:end]}
            let van = trakya_clock()
            assert(izmit > 0 && van >= izmit)
            edirne[nis] = van - izmit
        }}
        for nis in 0..<{repeats + 1} {{ print(edirne[nis]) }}"""
    return "import system\n" + text[:start] + timed + text[end:] + CLOCK


def compile_object(args, directory, name, label, gemm_size):
    command = [str(args.binary.resolve()), "--target=x86_64-linux", "--link-libc=on",
               "--profile=release", "-O2"]
    obj = directory / f"{label}.o"
    with tempfile.TemporaryDirectory(dir=directory) as tmp:
        source = Path(tmp) / f"{name}.yugo"
        source.write_text(instrument(name, args.repeats, gemm_size))
        # Start with an empty build cache, independent of the driver JIT cache.
        env = dict(os.environ, YUGO_CACHE=str(Path(tmp).resolve() / "cache"))

        def build():
            start = time.monotonic()
            result = subprocess.run([*command, "--gpu-target=" + args.gpu_target, "--time-passes",
                                     "--gpu-library=" + args.gpu_library, "-c", source, "-o", obj],
                                    env=env, stderr=subprocess.PIPE, text=True,
                                    timeout=960 if args.gpu_library in ("cubin", "hybrid") else 240)
            if result.returncode:
                raise RuntimeError(result.stderr)
            return time.monotonic() - start, result.stderr.count("/cubin-cache-hit:")

        elapsed, _ = build()
        rebuild, hits = build()
        sizes = {}
        for profile in args.gpu_target.split(","):
            ptx = source.with_suffix(".ptx")
            subprocess.run([*command, "--gpu-target=" + profile, "--emit-ptx", source, "-o", ptx],
                           check=True, timeout=180)
            sizes[profile] = ptx.stat().st_size
    return {"compile_s": elapsed, "rebuild_s": rebuild, "cubin_cache_hits": hits,
            "object_bytes": obj.stat().st_size, "ptx_bytes": sizes}


def samples(name, output, repeats):
    lines = output.splitlines()
    results = {}
    for phase in (["full", "causal"] if name == "attention" else ["launch"]):
        ns = [int(x) for x in lines[:repeats + 1]]
        if len(ns) != repeats + 1 or min(ns) <= 0:
            raise ValueError(f"Invalid timing for {name}")
        del lines[:repeats + 1]
        results[phase] = {"first_us": ns[0] / 1000,
                          "warm_median_us": statistics.median(ns[1:]) / 1000}
        if name == "reduce":
            checks, lines = lines[:5], lines[5:]
            valid = list(map(float, checks)) == [4059, 4131, 4203, 4029.5, 16422.5]
        else:
            # The hash and maximum error vary with the hardware.
            count = 4 if name == "attention" else 3
            checks, lines = lines[:count], lines[count:]
            valid = checks[2:] == ["true"] * (count - 2)
        if not valid:
            raise ValueError(f"{name} validation failed: {checks}")
    if lines:
        raise ValueError(f"Unexpected {name} output: {lines}")
    return results


def measure(args, directory, name, label):
    libraries = args.runtime_dir or args.binary.resolve().parent
    executable = directory / label
    subprocess.run(["cc", directory / f"{label}.o", libraries / "libyugo_gpu_cuda.a", "-lstdc++",
                    libraries / "libyugo_runtime.a", "-pthread", "-ldl", "-o", executable],
                   check=True, timeout=60)
    modes = {}
    for mode in args.modes.split(","):
        # Avoid the user's driver cache and don't let one mode prime the next.
        with tempfile.TemporaryDirectory(dir=directory) as cache:
            env = dict(os.environ, YUGO_CUDA_MEMORY=mode, CUDA_CACHE_PATH=cache)
            def launch():
                run = subprocess.run([executable], env=env, check=True, text=True,
                                     stdout=subprocess.PIPE, timeout=120)
                return samples(name, run.stdout, args.repeats)

            first = launch()
            second = launch()
            for phase, times in first.items():
                times["second_process_us"] = second[phase]["first_us"]
            modes[mode] = first
    return modes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "build/release/yugoc")
    parser.add_argument("--runtime-dir", type=Path, help="Directory containing both Linux archives")
    parser.add_argument("--gpu-target", default="sm_90,sm_80,sm_86")
    parser.add_argument("--gpu-library", choices=["auto", "source", "cubin", "hybrid"],
                        default="auto", help="Use cubin or hybrid to measure ptxas and cubin reuse")
    parser.add_argument("--repeats", type=int, default=31)
    parser.add_argument("--gemm-sizes", type=int, nargs="+", metavar="N",
                        help="Benchmark square GEMMs of these sizes (default 256)")
    parser.add_argument("--modes", default="auto,managed,explicit")
    parser.add_argument("--objects", type=Path, help="Only cross-compile objects into a new directory")
    args = parser.parse_args()
    if not 1 <= args.repeats <= 1000:
        parser.error("--repeats must be between 1 and 1000")
    if args.gemm_sizes is not None:
        if any(n < 1 or n > 8192 for n in args.gemm_sizes):
            parser.error("--gemm-sizes must be between 1 and 8192")
        if len(set(args.gemm_sizes)) != len(args.gemm_sizes):
            parser.error("--gemm-sizes must be distinct")
    if set(args.modes.split(",")) - {"auto", "managed", "explicit"}:
        parser.error("--modes must be a list of CUDA memory modes")
    if args.objects:
        args.objects.mkdir(parents=True)
    report = {"target": args.gpu_target, "library": args.gpu_library,
              "repeats": args.repeats, "workloads": {}}
    with tempfile.TemporaryDirectory() as tmp:
        directory = (args.objects or Path(tmp)).resolve()
        for name in WORKLOADS:
            sizes = args.gemm_sizes if name == "gemm" else None
            for size in sizes or [None]:
                label = f"gemm_{size}" if size is not None else name
                result = compile_object(args, directory, name, label, size)
                if not args.objects:
                    result["timings"] = measure(args, directory, name, label)
                report["workloads"][label] = result
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
