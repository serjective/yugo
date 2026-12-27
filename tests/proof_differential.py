#!/usr/bin/env python3
"""Compare a reproducible executable-export corpus in five execution engines.

Requires a native yugoc, Lean/Lake and HOL4/Holmake. Evidence is retained under
build/proof-differential; generated projects use isolated temporary directories.
This is finite translation testing, not a proof that the compiler is correct.
"""
import argparse
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import tempfile
import time

REPO = Path(__file__).resolve().parents[1]
OPS = {"add": "+", "sub": "-", "mul": "*", "wrap_add": "&+", "wrap_sub": "&-",
       "wrap_mul": "&*", "div": "/", "rem": "%", "left": "<<", "right": ">>",
       "and": "&", "or": "|", "xor": "^"}
TRAPS = {1: "integer overflow", 2: "division by zero", 3: "numeric conversion out of range",
         4: "invalid shift count", 5: "index out of bounds"}


@dataclass
class Case:
    name: str
    function: str
    width: int
    signed: bool
    args: list
    value: int = 0
    trap: int = 0

    def call(self, backend):
        args = []
        for kind, value in self.args:
            if kind == "op":
                args.append(("." + list(OPS)[value]) if backend == "yugo" else
                            (f"y_balkan_2eBalkanOp.c{value}" if backend == "lean" else
                             f"y_balkan_2eBalkanOp_c{value}"))
            elif kind == "bool":
                args.append(("T" if value else "F") if backend == "hol4" else
                            ("true" if value else "false"))
            else:
                bits = int(kind[1:])
                args.append(str(value) if backend == "yugo" else
                            (f"{value % (1 << bits)}#{bits}" if backend == "lean" else
                             f"({value % (1 << bits)}w:word{bits})"))
        if backend == "yugo":
            return self.function + "(" + ", ".join(args) + ")"
        return "y_balkan_2e" + self.function.replace("_", "_5f") + "_exec 67 " + " ".join(args)

    def proposition(self, backend):
        if self.trap:
            result = f"YugoExec.Result.trap {self.trap}" if backend == "lean" else f"YgxTrap {self.trap}"
        else:
            value = self.value % (1 << self.width)
            result = f"YugoExec.Result.ok {value}#{self.width}" if backend == "lean" else f"YgxOk ({value}w:word{self.width})"
        return self.call(backend) + " = " + result


def scalar(op, a, b, width, signed):
    lower = -(1 << (width - 1)) if signed else 0
    upper = (1 << (width - int(signed))) - 1
    if op in ("div", "rem"):
        if b == 0:
            return 0, 2
        q = (abs(a) // abs(b)) * (-1 if (a < 0) != (b < 0) else 1)
        if not lower <= q <= upper:
            return 0, 1
        return (q if op == "div" else a - q * b), 0
    if op in ("left", "right"):
        if not 0 <= b < width:
            return 0, 4
        value = a << b if op == "left" else a >> b
    elif op.endswith("add"):
        value = a + b
    elif op.endswith("sub"):
        value = a - b
    elif op.endswith("mul"):
        value = a * b
    else:
        value = {"and": a & b, "or": a | b, "xor": a ^ b}[op]
    if op in ("add", "sub", "mul") and not lower <= value <= upper:
        return 0, 1
    value %= 1 << width
    if signed and value > upper:
        value -= 1 << width
    return value, 0


def corpus(bitstream_only=False):
    cases, functions, sources = [], [], ["import core"]
    if not bitstream_only:
        scalar_cases(cases, functions, sources)
    bitstream_cases(cases, functions, sources)
    return cases, functions, "\n\n".join(sources)


def scalar_cases(cases, functions, sources):
    sources.append("enum BalkanOp {\n" + "\n".join("case " + op for op in OPS) + "\n}")
    seed = 67
    for width in (8, 16, 32, 64):
        for signed in (False, True):
            kind = ("i" if signed else "u") + str(width)
            function = "sofia_" + kind
            functions.append(function)
            sources.append(f"func {function}(_ op: BalkanOp, _ a: {kind}, _ b: {kind}) -> {kind} {{\n"
                           "switch op {\n" + "\n".join(f"case .{op}: return a {symbol} b" for op, symbol in OPS.items()) + "\n}\n}")
            lower = -(1 << (width - 1)) if signed else 0
            upper = (1 << (width - int(signed))) - 1
            for index, op in enumerate(OPS):
                pairs = [(0, 0), (67, 1), (upper, 1), (lower, upper), (upper, upper)]
                if signed:
                    pairs += [(lower, -1), (-67, 3), (67, -3)]
                if op in ("left", "right"):
                    pairs += [(67, width - 1), (67, width)]
                for _ in range(2):
                    seed = (seed * 6364136223846793005 + 1442695040888963407) % (1 << 64)
                    a = lower + seed % (upper - lower + 1)
                    seed = (seed * 6364136223846793005 + 1442695040888963407) % (1 << 64)
                    b = lower + seed % (upper - lower + 1)
                    pairs.append((a, b))
                for a, b in dict.fromkeys(pairs):
                    value, trap = scalar(op, a, b, width, signed)
                    cases.append(Case(f"{function}_{op}_{len(cases)}", function, width, signed,
                                      [("op", index), (kind, a), (kind, b)], value, trap))
            cast = "edirne_" + kind
            functions.append(cast)
            sources.append(f"func {cast}(_ a: i64, _ truncate: Bool) -> {kind} {{\n"
                           f"if truncate {{ return {kind}(truncating: a) }}\nreturn {kind}(a)\n}}")
            values = [-9223372036854775808, -129, -1, 0, 67, 127, 128, 255, 256, 65536, 9223372036854775807]
            for truncate in (False, True):
                for a in values:
                    value = a % (1 << width)
                    if signed and value > upper:
                        value -= 1 << width
                    trap = 0 if truncate or lower <= a <= upper else 3
                    cases.append(Case(f"{cast}_{len(cases)}", cast, width, signed,
                                      [("i64", a), ("bool", truncate)], value, trap))
    sources.append("""struct Skopje { var bytes: [u8; 4]; var total: u16 }
func izmir_update(_ state: inout Skopje, _ index: i8, _ value: u8) {
    state.bytes[Int(index)] = value
    state.total = u16(state.bytes[0]) + u16(state.bytes[1]) + u16(state.bytes[2]) + u16(state.bytes[3])
}
func skopje_array(_ index: i8, _ value: u8) -> u16 {
    var state = Skopje(bytes: [0, 1, 67, 255], total: 0)
    izmir_update(&state, index, value)
    return state.total
}
""")
    functions.append("skopje_array")
    for index in (-1, 0, 1, 2, 3, 4, 67):
        for value in (0, 67, 255):
            expected = 323 - [0, 1, 67, 255][index] + value if 0 <= index < 4 else 0
            cases.append(Case(f"skopje_array_{len(cases)}", "skopje_array", 16, False,
                              [("i8", index), ("u8", value)], expected, 0 if 0 <= index < 4 else 5))


def bitstream_cases(cases, functions, sources):
    # Include both endian orders, a nonzero byte offset and the count/rotation edge cases.
    sources.append("""func nis_window(_ offset: Int, _ big: Bool) -> u64 {
    let nis: [u8; 9] = [255, 0, 1, 2, 3, 4, 5, 6, 67]
    if big { return core.load_be<u64>(core.read_span(nis), at: offset) }
    return core.load_le<u64>(core.read_span(nis), at: offset)
}
func varna_bits(_ x: u32, _ n: Int) -> u32 {
    let a = core.rotate_left(core.reverse_bits(x), by: n)
    return a ^ core.rotate_right(core.byte_swap(x), by: n)
}
func izmit_counts(_ x: u32) -> Int {
    return core.leading_zeros(x) * 65536 + core.trailing_zeros(x) * 256 + core.count_ones(x)
}""")
    functions.extend(["nis_window", "varna_bits", "izmit_counts"])
    for big in (True, False):
        for offset in (0, 1, -1, 2):
            data = bytes([255, 0, 1, 2, 3, 4, 5, 6, 67])[offset:offset + 8]
            cases.append(Case(f"nis_window_{len(cases)}", "nis_window", 64, False,
                              [("i64", offset), ("bool", big)],
                              int.from_bytes(data, "big" if big else "little"),
                              0 if len(data) == 8 else 5))
    for x in (0, 1, 0x80000000, 0x12340080, 0xffffffff):
        trailing = (x & -x).bit_length() - 1 if x else 32
        counts = (32 - x.bit_length()) * 65536 + trailing * 256 + x.bit_count()
        cases.append(Case(f"izmit_counts_{x}", "izmit_counts", 64, True, [("u32", x)], counts))
        reverse = int(f"{x:032b}"[::-1], 2)
        swap = int.from_bytes(x.to_bytes(4, "big"), "little")
        for n in (-3, 0, 32, 67):
            k = n % 32
            left = (reverse << k) | (reverse >> (32 - k))
            right = (swap >> k) | (swap << (32 - k))
            cases.append(Case(f"varna_bits_{len(cases)}", "varna_bits", 32, False,
                              [("u32", x), ("i64", n)], (left ^ right) & 0xffffffff))


class Checks:
    def __init__(self, directory, timeout):
        self.directory, self.timeout, self.count = directory, timeout, 0
        self.log = (directory / "commands.jsonl").open("w")

    def run(self, argv, cwd, *, trap=0, env=None):
        self.count += 1
        argv = [str(arg) for arg in argv]
        started = time.monotonic()
        with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
            child = subprocess.Popen(argv, cwd=cwd, env=env, stdout=out, stderr=err, start_new_session=True)
            try:
                status = child.wait(timeout=self.timeout)
            except subprocess.TimeoutExpired:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait()
                status = "timeout"
            out.seek(0)
            err.seek(0)
            stdout, stderr = out.read(), err.read()
        prefix = self.directory / f"command-{self.count:04}"
        prefix.with_suffix(".stdout").write_bytes(stdout)
        prefix.with_suffix(".stderr").write_bytes(stderr)
        self.log.write(json.dumps(dict(argv=argv, cwd=str(cwd), status=status,
                                      seconds=time.monotonic() - started, trap=trap)) + "\n")
        self.log.flush()
        if trap:
            reason_matches = TRAPS[trap].encode() in stderr or (
                trap == 1 and b"integer division overflow" in stderr) or (
                trap == 5 and b"integer load outside its byte span" in stderr)
            assert status == 101 and reason_matches, (argv, status, stderr[-2500:])
        else:
            assert status == 0, (argv, status, stdout[-2500:], stderr[-2500:])
        return stdout


def prover(checks, project, backend, tool, cases, report):
    work = project / f"proofs/{backend}"
    symbols = report["symbols"]
    if backend == "lean":
        source = "import YugoExport\nset_option maxRecDepth 16384\n"
        # Separate definitions bound compiler simplification work per declaration.
        groups = (len(cases) + 31) // 32
        for index in range(groups):
            source += f"def sofia_{index} : IO Unit := do\n"
            for case in cases[index * 32:(index + 1) * 32]:
                source += f'  unless decide ({case.proposition(backend)}) do throw (IO.userError "{case.name}")\n'
        source += "def main : IO Unit := do\n"
        for index in range(groups):
            source += f"  sofia_{index}\n"
        source += f'  IO.println "{len(cases)} executions checked"\n'
        (work / "Differential.lean").write_text(source)
        lake = tool.parent / "lake"
        env = dict(os.environ, LEAN_NUM_THREADS="2")
        checks.run([lake, "update"], work, env=env)
        checks.run([lake, "build"], work, env=env)
        checks.run([lake, "env", "lean", "--run", "Differential.lean"], work, env=env)
    else:
        modules = [Path(s["artifact"]).stem.removesuffix("Script") for s in symbols]
        names = [s["name"] for s in symbols]
        source = "open HolKernel Parse boolLib bossLib YugoExportTheory YugoExecTheory YugoTypesTheory " + " ".join(m + "Theory" for m in modules) + ";\n"
        source += 'val _ = new_theory "Differential";\nval cs = wordsLib.words_compset ();\n'
        source += "val _ = intReduce.add_int_compset cs;\nval _ = integer_wordLib.add_integer_word_compset cs;\n"
        # Register computational datatype rules, not their raw representations.
        # Nullary enum constructor definitions unfold to num2enum, whose
        # computation rules fold back to constructors and would make CBV loop.
        source += "val _ = computeLib.auto_import_definitions := false;\n"
        source += "val _ = List.app (computeLib.add_datatype_info cs) (List.filter (fn info => "
        source += 'let val (thy, _) = TypeBasePure.ty_name_of info in thy = "YugoTypes" orelse thy = "YugoExec" end) (TypeBase.elts ()));\n'
        primitives = ["bind", "bool_eq", "bool_xor", "bool_and", "bool_or", "bool_not",
                      "value", "fits", "checked", "add", "sub", "mul", "neg", "quot",
                      "divrem", "cast", "shift", "get", "set", "leading_zeros", "trailing_zeros",
                      "load_bytes", "bytes_word", "byte_swap"]
        rules = ["ygx_" + name + "_def" for name in primitives]
        if any(case.function == "skopje_array" for case in cases):
            rules += ["y_balkan_2eSkopje_f0_def", "y_balkan_2eSkopje_f1_def"]
        rules += [s["name"] + "_def" for s in symbols]
        rules += [s["interface"] + "_def" for s in symbols]
        source += "val _ = computeLib.add_thms [" + ", ".join(rules) + "] cs;\n"
        source += "fun edirne_numeric th = LIST_CONJ (map (numLib.SUC_RULE o GEN_ALL) (CONJUNCTS (SPEC_ALL th)));\n"
        source += "val _ = computeLib.add_thms [" + ", ".join("edirne_numeric " + name + "_eval_def" for name in names) + "] cs;\n"
        # Individual theorems keep simplifier depth bounded and failures localized.
        for case in cases:
            source += f"Theorem {case.name}:\n  {case.proposition(backend)}\nProof\n  CONV_TAC (computeLib.CBV_CONV cs)\nQED\n"
        source += "val _ = export_theory();\n"
        (work / "DifferentialScript.sml").write_text(source)
        checks.run([tool, "--qof", "-j2", "DifferentialTheory.uo"], work)
    print(f"{backend}: {len(cases)} scalar and aggregate executions agree", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--hol4", type=Path, required=True)
    parser.add_argument("--timeout", type=int, default=900)
    parser.add_argument("--bitstream", action="store_true", help="run only bit and byte operations")
    args = parser.parse_args()
    compiler = args.compiler.resolve()
    cases, functions, source = corpus(args.bitstream)
    evidence = REPO / "build/proof-differential"
    evidence.mkdir(parents=True, exist_ok=True)
    evidence = Path(tempfile.mkdtemp(prefix="run-", dir=evidence))
    checks = Checks(evidence, args.timeout)
    (evidence / "cases.json").write_text(json.dumps([asdict(case) for case in cases], indent=2) + "\n")
    with tempfile.TemporaryDirectory(prefix="balkan-", dir=evidence) as temporary:
        project = Path(temporary)
        (project / "src").mkdir()
        (project / "src/operations.yugo").write_text(source)
        manifest = ('[package]\nname = "balkan"\nversion = "0.1.0"\nkind = "executable"\nyugo = "0.1"\n'
                    '[profile.release]\noptimization = 2\noverflow-checks = true\n[proof]\nroots = ' +
                    json.dumps(["balkan." + name for name in functions]) + '\n')
        (project / "yugo.toml").write_text(manifest)
        good = [case for case in cases if not case.trap]
        bad = [case for case in cases if case.trap]
        main_source = "import core\nimport system\nfunc sofia_success() {\n"
        for case in good:
            main_source += f"  assert({case.call('yugo')} == {case.value}) // {case.name}\n"
        main_source += "}\nfunc edirne_trap(_ index: Int) -> Int {\n  switch index {\n"
        for index, case in enumerate(bad, 1):
            main_source += f"  case {index}: _ = {case.call('yugo')}; return 67 // {case.name}\n"
        main_source += "  default: sofia_success(); return 0\n  }\n}\n"
        main_source += """func main() -> Int {
    switch system.Environment.arguments(allocator: core.system_allocator()) {
    case .err(_): return 68
    case .ok(let arguments): return edirne_trap(arguments.span().count - 1)
    }
}
"""
        (project / "src/main.yugo").write_text(main_source)
        shutil.copytree(project / "src", evidence / "src", dirs_exist_ok=True)
        (evidence / "yugo.toml").write_text(manifest)
        for flags, profile in (([], "debug"), (["--release"], "release")):
            checks.run([compiler, "build", *flags], project)
            binary = project / "build" / profile / "balkan"
            checks.run([binary], project)
            for index, case in enumerate(bad, 1):
                checks.run([binary, *(["67"] * index)], project, trap=case.trap)
            print(f"{profile}: {len(good)} values and {len(bad)} expected traps agree", flush=True)
        checks.run([compiler, "run", "--interpret", "--steps", "10000000"], project)
        for index, case in enumerate(bad, 1):
            checks.run([compiler, "run", "--interpret", "--", *(["67"] * index)],
                       project, trap=case.trap)
        print(f"interpreter: {len(good)} values and {len(bad)} expected traps agree", flush=True)
        for backend, tool in (("lean", args.lean.resolve()), ("hol4", args.hol4.resolve())):
            result = checks.run([compiler, "proof", "init", "--backend", backend], project)
            report = json.loads(result)["projects"][0]
            (evidence / f"export-{backend}.json").write_bytes(result)
            try:
                prover(checks, project, backend, tool, cases, report)
            finally:
                shutil.copytree(project / f"proofs/{backend}", evidence / backend,
                                ignore=shutil.ignore_patterns(".lake", ".hol"), dirs_exist_ok=True)
    checks.log.close()
    print(f"Five engines agree on {len(cases)} cases; evidence: {evidence}", flush=True)


if __name__ == "__main__":
    main()
