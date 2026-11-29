#!/usr/bin/env python3
"""Vardar-8 checks: builds, tests, differential traces, Lean-certified verification and the
README's mutation table. Python standard library only; every tool runs as an argument
vector with a deadline."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]


class Checks:
    def __init__(self, timeout, log):
        self.timeout = timeout
        self.log = log
        self.count = 0

    def run(self, args, *, cwd=None, status=0, stdout=None, env=None):
        args = [str(arg) for arg in args]
        start = time.monotonic()
        result = subprocess.run(args, capture_output=True, cwd=cwd, timeout=self.timeout,
                                env=env)
        self.count += 1
        if "verify" in args and "--verify-json" in args and result.stdout:
            report_name = "verification-selection.json" if "--verify-only" in args else "verification-main.json"
            (ROOT / "build" / report_name).write_bytes(result.stdout)
        entry = {"args": args, "cwd": str(cwd) if cwd else None,
                 "seconds": round(time.monotonic() - start, 3), "status": result.returncode,
                 "stdout_bytes": len(result.stdout),
                 "stderr": result.stderr.decode("utf-8", errors="replace")[-4000:]}
        self.log.write(json.dumps(entry, ensure_ascii=False) + "\n")
        self.log.flush()
        if status is not None:
            assert result.returncode == status, (entry, result.stdout[-4000:])
        if stdout is not None:
            assert result.stdout == stdout, (args, stdout[:200], result.stdout[:200])
        return result


def verify_args(compiler, tools, manifest, *extra):
    return [compiler, "verify", "--manifest-path", manifest, "--verify-solver", tools.z3,
            "--verify-lean", tools.lean, "--verify-lean-cache", tools.cache, *extra]


def report(result):
    return json.loads(result.stdout)


def functions(data):
    return {f["name"]: f["status"] for f in data["functions"]}


def main_verification(checks, compiler, tools):
    print("yugoc verify: certification, translation, refinement theorems, 67 runs each",
          flush=True)
    result = checks.run(verify_args(compiler, tools, ROOT / "yugo.toml", "--verify-json",
                                    "--verify-runs", "67"))
    data = report(result)
    assert data["complete"] and data["trust"] == "lean-kernel", (data["complete"], data["trust"])
    certification = data["certification"]
    assert certification["checked"] == certification["obligations"], certification
    assert all(status == "proved" for status in functions(data).values())
    assert data["translation"]["error"] == "" and "vardar8.step" in data["translation"]["functions"]
    theorems = {t["name"]: t["status"] for t in data["theorems"]}
    assert theorems.get("Vardar.run_refines") == "checked", theorems
    assert all(status == "checked" for status in theorems.values()), theorems
    claims = data["refinements"]
    assert len(claims) == 8 and all(c["status"] == "checked" for c in claims), claims
    assert sum(c["claim"] == "finite-trace" for c in claims) == 1, claims
    agreements = [t for t in data["theorems"] if t.get("claim") == "model-agreement"]
    assert len(agreements) == 3 and all(t["goal"] for t in agreements), agreements
    ran = set()
    for function in data["functions"]:
        runs = function.get("runs", {})
        if runs.get("requested"):
            assert not runs["untestable"] and runs["passed"] > 0, function
            assert runs["failed"] == 0 and runs["inconclusive"] == 0, function
            ran.add(function["name"])
    assert ran == {"vardar8." + name for name in ("adc", "mask", "lsr", "mul", "inc", "jmp",
                                                   "step")}, ran
    return data


def lean_differential(checks, tools, seed, count, expected):
    print(f"Lean differential trace {seed} {count}", flush=True)
    work = ROOT / "build/lean-differential"
    shutil.rmtree(work, ignore_errors=True)
    (work / "out").mkdir(parents=True)
    shutil.copy2(ROOT / "build/lean/YugoExport.lean", work)
    for name in ("Spec", "RefinementGoals", "Differential"):
        shutil.copy2(ROOT / "proofs" / f"{name}.lean", work)
    libraries = sorted(Path(tools.cache).glob("lean-*/stamp"), key=lambda p: p.stat().st_mtime)
    assert libraries, "no compiled Yugo Lean library in the cache"
    lean_bin = Path(tools.lean).resolve().parent
    libdir = checks.run([tools.lean, "--print-libdir"]).stdout.decode().strip()
    env = dict(os.environ, PATH=f"{lean_bin}:{os.environ.get('PATH', '')}",
               LEAN_PATH=f"{work / 'out'}:{libraries[-1].parent}:{libdir}")
    for name in ("YugoExport", "Spec", "RefinementGoals"):
        checks.run([tools.lean, "-R", work, "-o", work / "out" / f"{name}.olean",
                    work / f"{name}.lean"], cwd=work, env=env)
    result = checks.run([tools.lean, "--run", work / "Differential.lean", seed, count],
                        cwd=work, env=env, stdout=expected)
    assert b"mismatches 0" in result.stderr, result.stderr


def mutate(directory, path, old, new):
    file = directory / path
    text = file.read_text()
    assert old in text, (path, old)
    file.write_text(text.replace(old, new, 1))


def mutations(checks, compiler, tools, temp):
    """The README's mutation table: each case on a fresh copy of the project."""
    cases = [
        ("adc carry threshold >= 255", "src/cpu.yugo", "cpu.carry = (sum >> 8) != 0",
         "cpu.carry = sum >= 255", ["--verify-only", "vardar8.adc"], "unproven", None),
        ("lsr carry from bit 7", "src/cpu.yugo", "cpu.carry = cpu.a % 2 == 1",
         "cpu.carry = cpu.a >= 128", ["--verify-only", "vardar8.lsr"], "unproven", None),
        ("mul drops the high byte", "src/cpu.yugo", "cpu.b = u8(product >> 8)", "cpu.b = 0",
         ["--verify-only", "vardar8.mul"], "unproven", None),
        ("byte_product without the shift_add call", "src/cpu.yugo",
         "    shift_add(MathInt(a), MathInt(b), 8)\n", "",
         ["--verify-only", "vardar8.byte_product"], "unknown", None),
        ("shift_add proof replaced by sorry", "proofs/Vardar.lean",
         "YugoGoals.vardar8.shift_add := by", "YugoGoals.vardar8.shift_add := by\n  sorry\n  all_goals",
         ["--verify-only", "vardar8.byte_product"], "E0405", None),
        ("shift_add restated as True", "proofs/Vardar.lean",
         "theorem vardar8.shift_add : YugoGoals.vardar8.shift_add := by",
         "theorem vardar8.shift_add : True := trivial\ntheorem unused : YugoGoals.vardar8.shift_add := by",
         ["--verify-only", "vardar8.byte_product"], "E0405", None),
        ("inc bug with weakened DSL relation", "src/model.yugo",
         "        next zero = value == 0\n        next pc = before.pc &+ 1\n        preserve b, carry",
         "        next zero where true\n        next pc = before.pc &+ 1\n        preserve b, carry",
         ["--verify-only", "vardar8.step"], "refinement",
         ("src/cpu.yugo", "cpu.zero = cpu.a == 0\n    cpu.pc = cpu.pc &+ 1\n}\n\nfunc jmp",
          "cpu.zero = false\n    cpu.pc = cpu.pc &+ 1\n}\n\nfunc jmp")),
        ("agreement restated as True", "proofs/ModelAgreement.lean",
         "theorem model_agrees : ModelAgrees := by", "theorem model_agrees : True := by trivial\ntheorem unused : ModelAgrees := by",
         ["--verify-only", "vardar8.step"], "refinement", None),
        ("reference model with a wrong zero flag", "proofs/Spec.lean",
         "zero := decide ((s.a + 1) % 256 = 0)", "zero := decide ((s.a + 1) % 256 = 1)",
         ["--verify-only", "vardar8.step"], "refinement", None),
    ]
    for index, (name, path, old, new, extra, expected, second) in enumerate(cases):
        print(f"Mutation: {name}", flush=True)
        copy = temp / f"mutation-{index}"
        shutil.copytree(ROOT, copy, ignore=shutil.ignore_patterns("build"))
        manifest = copy / "yugo.toml"
        text = manifest.read_text().replace("certify = true", "certify = false")
        if expected != "refinement":
            text = re.sub(r'(?m)^(translate|refine|model-agreements|lean-theorems) = .*\n', "", text)
        manifest.write_text(text)
        mutate(copy, path, old, new)
        if second:
            mutate(copy, *second)
        result = checks.run(verify_args(compiler, tools, manifest, "--verify-json", *extra),
                            status=1)
        stderr = result.stderr.decode("utf-8", errors="replace")
        data = report(result)
        statuses = functions(data)
        if expected in ("unproven", "unknown"):
            target = extra[1]
            assert statuses[target] == expected, (name, statuses)
        elif expected == "E0405":
            assert "E0405" in stderr, (name, stderr)
            assert statuses["vardar8.shift_add"] != "proved", (name, statuses)
        else:
            assert all(status == "proved" for status in statuses.values()), (name, statuses)
            failed = [t for t in data["theorems"] if t["status"] != "checked"]
            assert failed, (name, data["theorems"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", default="yugoc")
    parser.add_argument("--z3", default=os.environ.get("YUGO_Z3", "z3"))
    parser.add_argument("--lean", default=os.environ.get("YUGO_LEAN", "lean"))
    parser.add_argument("--timeout", type=float, default=900)
    parser.add_argument("--skip-mutations", action="store_true")
    options = parser.parse_args()

    def tool(value, what):
        found = shutil.which(value)
        if not found:
            parser.error(f"{what} not found: {value}")
        return str(Path(found).resolve())

    compiler = tool(options.compiler, "compiler")
    options.z3 = tool(options.z3, "Z3")
    options.lean = tool(options.lean, "Lean")
    options.cache = str(ROOT / "build/lean-cache")
    (ROOT / "build").mkdir(exist_ok=True)
    log_path = ROOT / "build/validation.jsonl"
    with log_path.open("w") as log, tempfile.TemporaryDirectory(prefix="validate-",
                                                                dir=ROOT / "build") as temp:
        temp = Path(temp)
        checks = Checks(options.timeout, log)
        manifest = ROOT / "yugo.toml"
        print("Check, interpreted tests, native tests at O0 and O2", flush=True)
        checks.run([compiler, "check", "--manifest-path", manifest])
        checks.run([compiler, "test", "--manifest-path", manifest, "--interpret"])
        checks.run([compiler, "test", "--manifest-path", manifest])
        checks.run([compiler, "test", "--manifest-path", manifest, "--release"])
        executables = []
        for profile, flags in (("debug", []), ("release", ["--release"])):
            checks.run([compiler, "build", "--manifest-path", manifest, *flags])
            executable = temp / f"vardar8-{profile}"
            shutil.copy2(ROOT / "build" / profile / "vardar8", executable)
            executables.append(executable)
            checks.run([executable], status=67)
        checks.run([compiler, "run", "--manifest-path", manifest, "--interpret"], status=67)
        print("Trace 67 67: interpreter, O0 and O2 agree", flush=True)
        trace = checks.run([compiler, "run", "--manifest-path", manifest, "--interpret", "--",
                            "trace", "67", "67"]).stdout
        assert trace.count(b"\n") == 67
        for executable in executables:
            checks.run([executable, "trace", "67", "67"], stdout=trace)
        main_verification(checks, compiler, options)
        lean_differential(checks, options, "67", "67", trace)
        if not options.skip_mutations:
            mutations(checks, compiler, options, temp)
        print(f"PASS: {checks.count} subprocess checks; seed 67; log: {log_path}", flush=True)


if __name__ == "__main__":
    main()
