#!/usr/bin/env python3
"""Cross-build and verify the Yugo IA-32 ABI, with optional Windows execution."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
FIXTURE = ROOT / "tests/fixtures/ia32"
PLATFORM = ROOT / "tests/fixtures/platform"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--compiler", type=Path, default=ROOT / "build/release/yugoc")
parser.add_argument("--clang", default="clang")
parser.add_argument("--objdump", default="llvm-objdump")
parser.add_argument("--readobj", default="llvm-readobj")
parser.add_argument("--skopjemu", type=Path, default=Path.home() / "yugoprog/skopjemu")
parser.add_argument("--wine", type=Path)
parser.add_argument("--build-only", action="store_true")
parser.add_argument("--rng", action="store_true",
                    help="test unseeded collections with the Skopjemu guest entropy drivers")
args = parser.parse_args()
compiler = args.compiler.resolve()


def run(*command, expected=0, timeout=90, env=None):
    result = subprocess.run(command, capture_output=True, timeout=timeout, env=env)
    if result.returncode != expected:
        raise RuntimeError(f"{command!r} returned {result.returncode}\n"
                           f"{result.stdout[-2048:]!r}\n{result.stderr[-2048:]!r}")
    return result.stdout.decode(errors="replace")


def audit(*files):
    for file in files:
        code = run(args.objdump, "-d", "--no-show-raw-insn", file)
        # Also catch register-free SIMD state and memory operations.
        pattern = r"\b([xyz]mm\d+|mm[0-7]|emms|[lsm]fence|ldmxcsr|stmxcsr|maskmovq|movnti|vzeroupper)\b"
        hit = re.search(pattern, code, re.I)
        if hit or "<unknown>" in code:
            raise RuntimeError(f"Unverified scalar code in {file}: {hit or 'unknown opcode'}")


def check_image(path, windows):
    header = path.read_bytes()
    if windows:
        offset = int.from_bytes(header[60:64], "little")
        assert header[offset:offset + 6] == b"PE\0\0\x4c\x01"
        assert header[offset + 24:offset + 26] == b"\x0b\x01"
        imports = run(args.readobj, "--coff-imports", path).lower()
        assert not any(name in imports for name in ("msvcrt", "ucrtbase", "vcruntime"))
    else:
        assert header[:6] == b"\x7fELF\x01\x01" and header[16:20] == b"\x02\0\x03\0"
        segments = run(args.readobj, "--program-headers", path)
        assert "PT_INTERP" not in segments and "PT_DYNAMIC" not in segments


with tempfile.TemporaryDirectory(prefix="yugo-ia32-") as temp:
    work = Path(temp)
    linux, windows = [], []
    # Build trees also expose unlinked native and instrumented runtime members.
    runtime = compiler.parent / "runtime"
    for directory, pattern in (("x86-x87-windows/objects", "*.obj"),
                               ("x86-x87-linux/freestanding", "*.o")):
        objects = sorted((runtime / directory).glob(pattern))
        if objects:
            audit(*objects)
            print(f"Audited {len(objects)} scalar objects under {directory}")
    for opt, profile in (("-O0", "debug"), ("-O2", "release")):
        for scalar in (False, True):
            flavor = "x87" if scalar else "sse2"
            flags = [opt, "--profile=" + profile]
            if scalar:
                flags.append("--cpu-features=-sse2")
            for os_name, triple in (("linux", "i686-unknown-linux-gnu"),
                                    ("windows", "i686-pc-windows-msvc"),
                                    ("macos", "i386-apple-macosx10.14")):
                prefix = work / f"{os_name}-{profile}-{flavor}"
                cc = [args.clang, "--target=" + triple, "-march=i686", opt,
                      "-ffreestanding", "-fno-stack-protector"]
                cc += ["-mno-mmx", "-mno-sse", "-mno-sse2"] if scalar else ["-msse2"]
                helper = prefix.with_suffix(".o")
                run(*cc, "-c", FIXTURE / "ankara.c", "-o", helper)
                yugo = [compiler, "--target=x86-" + os_name, *flags]
                if os_name == "macos":
                    obj = prefix.with_suffix(".yugo.o")
                    run(*yugo, "-c", FIXTURE / "ankara.yugo", FIXTURE / "varna_c.yugo",
                        "-o", obj)
                    for file in (obj, helper):
                        assert file.read_bytes()[:8] == b"\xce\xfa\xed\xfe\x07\0\0\0"
                    if scalar:
                        audit(obj, helper)
                    continue
                exe = prefix.with_suffix(".exe")
                callback = "varna_c.yugo" if os_name == "linux" else "varna.windows.yugo"
                run(*yugo, FIXTURE / "ankara.yugo", FIXTURE / callback,
                    "--link-object", helper, "-o", exe)
                check_image(exe, os_name == "windows")
                if scalar:
                    audit(helper, exe)
                programs = windows if os_name == "windows" else linux
                programs.append(exe)
                system = prefix.with_suffix(".system.exe")
                run(*yugo, FIXTURE / "sofia.yugo", "-o", system)
                check_image(system, os_name == "windows")
                if scalar:
                    audit(system)
                programs.append(system)
                if os_name == "linux" and args.rng:
                    collection = prefix.with_suffix(".hash")
                    run(*yugo, FIXTURE / "beograd.yugo", "-o", collection)
                    check_image(collection, False)
                    if scalar:
                        audit(collection)
                    linux.append(collection)
                if os_name == "windows":
                    dll = prefix.with_suffix(".dll")
                    run(*yugo, "--emit-dll", FIXTURE / "edirne.windows.yugo", "-o", dll)
                    check_image(dll, True)
                    assert "_edirne@4" in run(args.readobj, "--coff-exports", dll)
                    client = prefix.with_suffix(".client.exe")
                    run(*yugo, FIXTURE / "nis.windows.yugo", "--link-object",
                        dll.with_suffix(".lib"), "-o", client)
                    check_image(client, True)
                    if scalar:
                        audit(dll, client)
                    windows.append(client)
            print(f"{profile} {flavor} cross-builds passed", flush=True)

    for os_name, name, programs in (("linux", "belgrade", linux), ("windows", "uskudar", windows)):
        exe = work / (name + ".exe")
        run(compiler, "--target=x86-" + os_name, PLATFORM / (name + ".yugo"), "-o", exe)
        programs.append(exe)

    if not args.build_only:
        subprocess.run([sys.executable, Path(__file__).with_name("test_linux_x86_skopjemu.py"),
                        "--skopjemu", args.skopjemu, *(["--rng"] if args.rng else []), *linux],
                       timeout=660, check=True)
        if args.wine:
            env = dict(os.environ, WINEPREFIX=str(work / "prefix"), WINEDEBUG="-all",
                       WINEDLLOVERRIDES="mscoree,mshtml=")
            for program in windows:
                run(args.wine, program, env=env, expected=67, timeout=120)
                print(f"Wine passed {program.name}")
        else:
            print("Windows execution skipped. Supply --wine to enable it.")
    print("Skopjemu advertises SSE2. No execution on a CPU without SSE2 was verified.")
