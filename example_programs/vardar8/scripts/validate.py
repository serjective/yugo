#!/usr/bin/env python3
"""Validate the executable, independent architecture, and native proof projects."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parents[1]


def architecture(cpu, instruction):
    a, b, carry, zero, pc = cpu
    op, operand = instruction
    if op == 0:
        total = a + operand + carry
        a, carry, zero, pc = total % 256, total >= 256, total % 256 == 0, (pc + 2) % 65536
    elif op == 1:
        a &= operand
        carry, zero, pc = False, a == 0, (pc + 2) % 65536
    elif op == 2:
        carry, a = a % 2 == 1, a // 2
        zero, pc = a == 0, (pc + 1) % 65536
    elif op == 3:
        total = a * b
        a, b, zero, pc = total % 256, total // 256, total == 0, (pc + 1) % 65536
    elif op == 4:
        a = (a + 1) % 256
        zero, pc = a == 0, (pc + 1) % 65536
    else:
        pc = operand
    return a, b, bool(carry), bool(zero), pc


def vectors(seed=67, count=68):
    state = seed
    def next_bits():
        nonlocal state
        state = (state * 1664525 + 1013904223) % (1 << 32)
        return state
    cases = []
    for index in range(count):
        bits = next_bits()
        cpu = bits & 255, bits >> 8 & 255, bool(bits >> 16 & 1), False, bits >> 17 & 65535
        program = [(4, 0)] * 67
        length = index % 68
        final = cpu
        for offset in range(length):
            bits = next_bits()
            op = bits % 6
            program[offset] = op, bits >> 8 & (65535 if op == 5 else 255)
            final = architecture(final, program[offset])
        cases.append((cpu, program, length, final))
    return cases


class Checks:
    def __init__(self, timeout, log):
        self.timeout, self.log = timeout, log

    def run(self, argv, *, cwd=ROOT, expected=0, output=None, env=None):
        argv = [str(arg) for arg in argv]
        started = time.monotonic()
        result = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, timeout=self.timeout)
        self.log.write(json.dumps({"argv": argv, "cwd": str(cwd), "exit": result.returncode,
                                  "seconds": time.monotonic() - started,
                                  "stderr": result.stderr.decode(errors="replace")[-8000:]}) + "\n")
        self.log.flush()
        if output:
            Path(output).write_bytes(result.stdout)
        assert result.returncode == expected, (argv, result.stdout[-8000:], result.stderr[-8000:])
        return result.stdout


def word(value, width, backend):
    return f"{value}#{width}" if backend == "lean" else f"{value}w"


def cpu_term(cpu, backend):
    a, b, carry, zero, pc = cpu
    flag = lambda v: ("true" if v else "false") if backend != "hol4" else ("T" if v else "F")
    constructor = "y_vardar8_2eCpu.mk" if backend == "lean" else "y_vardar8_2eCpu_mk"
    return f"({constructor} {word(a, 8, backend)} {word(b, 8, backend)} {flag(carry)} {flag(zero)} {word(pc, 16, backend)})"


def program_term(program, backend):
    prefix = "y_vardar8_2eInstruction.c" if backend == "lean" else "y_vardar8_2eInstruction_c"
    terms = []
    for op, operand in program:
        terms.append(f"({prefix}{op} {word(operand, 16 if op == 5 else 8, backend)})"
                     if op in (0, 1, 5) else prefix + str(op))
    return "[" + (", " if backend == "lean" else "; ").join(terms) + "]"


def prover_vectors(checks, backend, executable, cases, report):
    generated = ROOT / f"build/proof/{backend}/generated"
    work = ROOT / f"build/differential/{backend}"
    work.mkdir(parents=True, exist_ok=True)
    symbols = {item["source"]: item for item in report["symbols"]}
    runner = symbols["vardar8.run67"]["name"]
    propositions = []
    for cpu, program, count, final in cases:
        fuel = "256"
        ok = {"lean": "YugoExec.Result.ok", "hol4": "YgxOk"}[backend]
        propositions.append(f"{runner} {fuel} {cpu_term(cpu, backend)} {program_term(program, backend)} "
                            f"{word(count, 8, backend)} = {ok} {cpu_term(final, backend)}")
    cpu, program, _, _ = cases[0]
    for fuel, count, result in [(0, 0, {"lean": "YugoExec.Result.exhausted", "hol4": "YgxExhausted"}[backend]),
                                (256, 68, {"lean": "YugoExec.Result.trap 6", "hol4": "YgxTrap 6"}[backend])]:
        fuel_term = str(fuel)
        propositions.append(f"{runner} {fuel_term} {cpu_term(cpu, backend)} {program_term(program, backend)} "
                            f"{word(count, 8, backend)} = {result}")
    if backend == "lean":
        source = "import YugoExport\nset_option maxRecDepth 16384\ndef main : IO Unit := do\n"
        for index, proposition in enumerate(propositions):
            source += f'  unless decide ({proposition}) do throw (IO.userError "case {index}")\n'
        source += f'  IO.println "checked {len(propositions)} concrete executions"\n'
        path = work / "Differential.lean"
        path.write_text(source)
        checks.run([Path(executable).parent / "lake", "env", "lean", "--run", path],
                   cwd=ROOT / "proofs/lean", env=dict(os.environ, LEAN_NUM_THREADS="2"))
    else:
        modules = [Path(s["artifact"]).stem.removesuffix("Script") for s in report["symbols"]]
        functions = [s["name"] for s in report["symbols"]]
        source = "open HolKernel Parse boolLib bossLib YugoExecTheory YugoTypesTheory " + " ".join(m + "Theory" for m in modules) + ";\n"
        source += 'val _ = new_theory "Differential";\nval cs = wordsLib.words_compset ();\n'
        source += "val _ = intReduce.add_int_compset cs;\nval _ = integer_wordLib.add_integer_word_compset cs;\n"
        source += "val _ = List.app (computeLib.add_datatype_info cs) (TypeBase.elts ());\n"
        source += "val _ = computeLib.add_thms (List.concat (map (map snd o DB.definitions) [" + ", ".join(json.dumps(m) for m in ["YugoExec", "YugoTypes"] + modules) + "])) cs;\n"
        source += "fun edirne_numeric th = LIST_CONJ (map (numLib.SUC_RULE o GEN_ALL) (CONJUNCTS (SPEC_ALL th)));\n"
        source += "val _ = computeLib.add_thms [" + ", ".join("edirne_numeric " + f + "_eval_def" for f in functions) + "] cs;\n"
        source += "Theorem edirne_differential:\n  " + " /\\\n  ".join(f"({p})" for p in propositions)
        source += "\nProof\n  CONV_TAC (computeLib.CBV_CONV cs)\nQED\nval _ = export_theory();\n"
        (work / "DifferentialScript.sml").write_text(source)
        (work / "Holmakefile").write_text(f"INCLUDES = {generated}\n")
        checks.run([executable, "--qof", "-j2", "DifferentialTheory.uo"], cwd=work)


def main():
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument("--compiler", type=Path, default=REPO / "build/release/yugoc")
    parser.add_argument("--lean", default=os.environ.get("YUGO_LEAN", "lean"))
    parser.add_argument("--hol4", default=os.environ.get("YUGO_HOL4", "Holmake"))
    parser.add_argument("--timeout", type=int, default=900)
    parser.add_argument("--native-only", action="store_true")
    options = parser.parse_args()
    compiler = options.compiler.resolve()
    (ROOT / "build").mkdir(exist_ok=True)
    with (ROOT / "build/validation.jsonl").open("w") as log:
        checks = Checks(options.timeout, log)
        manifest = ROOT / "yugo.toml"
        for flags in (["--interpret"], [], ["--release"]):
            checks.run([compiler, "test", "--manifest-path", manifest, *flags])
        cases = vectors()
        expected = "".join(f"{index} {final[0]} {final[1]} {int(final[2])} {int(final[3])} {final[4]}\n"
                           for index, (_, _, _, final) in enumerate(cases)).encode()
        for flags in (["--interpret"], [], ["--release"]):
            actual = checks.run([compiler, "run", "--manifest-path", manifest, *flags,
                                 "--", "trace", "67", "68"])
            assert actual == expected, (flags, actual[:300], expected[:300])
        print("Interpreter, O0 and O2 match the independent model for lengths 0...67.", flush=True)
        if options.native_only:
            return
        selected = [cases[i] for i in [0, 1, 2, 3, 6, 7, 66, 67]]
        for op in range(6):
            cpu = (255, 255, True, False, 65535)
            instruction = (op, 67)
            selected.append((cpu, [instruction] + [(4, 0)] * 66, 1, architecture(cpu, instruction)))
        for backend, executable in [("lean", options.lean), ("hol4", options.hol4)]:
            executable = str(Path(executable).resolve()) if Path(executable).exists() else executable
            data = checks.run([compiler, "proof", "check", "--backend", backend, "--manifest-path", manifest,
                               f"--verify-{backend}", executable, "--verify-proof-timeout-ms",
                               str(min(options.timeout * 1000, 3600000))], output=ROOT / f"build/checked-{backend}.json")
            report = json.loads(data)["projects"][0]
            assert report["checked"] and len(report["claims"]) == 10, report
            assert all(c["status"] == "checked" for c in report["claims"])
            prover_vectors(checks, backend, executable, selected, report)
            print(f"{backend}: ten claims and sixteen concrete executions checked.", flush=True)


if __name__ == "__main__":
    main()
