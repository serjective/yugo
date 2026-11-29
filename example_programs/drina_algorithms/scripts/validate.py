#!/usr/bin/env python3
"""Drina checks: builds, tests, differential traces against a Python oracle, Lean-certified
verification and the README's mutation table. Python standard library only; every tool runs
as an argument vector with a deadline."""

import argparse
import bisect
import heapq
import json
import os
from pathlib import Path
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

    def run(self, args, *, cwd=None, status=0, stdout=None):
        args = [str(arg) for arg in args]
        start = time.monotonic()
        result = subprocess.run(args, capture_output=True, cwd=cwd, timeout=self.timeout)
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


def oracle(seed, count):
    """The trace of `drina trace SEED COUNT`, computed with Python's own algorithms."""
    state = seed

    def draw():
        nonlocal state
        state = (state * 1664525 + 1013904223) % 2**32
        return state

    def values(limit):
        return [draw() % limit for _ in range(draw() % 9)]

    lines = []
    for index in range(count):
        first, second = values(100), values(100)
        target = draw() % 100
        heap = []
        for value in first:
            heapq.heappush(heap, value)
        pops = [heapq.heappop(heap) for _ in range(len(first))]
        first.sort()
        second.sort()
        position = bisect.bisect_left(first, target)
        found = position < len(first) and first[position] == target
        shifted = [draw() % 1000 + 67 for _ in range(4)]
        for name, row in (("heap", pops), ("sort", first), ("sort", second)):
            lines.append(" ".join([str(index), name] + [str(v) for v in row]))
        lines.append(f"{index} search {target} {position} {'true' if found else 'false'}")
        lines.append(" ".join([str(index), "merge"] + [str(v) for v in sorted(first + second)]))
        lines.append(" ".join([str(index), "shift"] + [str(v) for v in shifted]))
    return ("\n".join(lines) + "\n").encode()


def verify_args(compiler, tools, manifest, *extra):
    return [compiler, "verify", "--manifest-path", manifest, "--verify-solver", tools.z3,
            "--verify-lean", tools.lean, "--verify-lean-cache", tools.cache, *extra]


def report(result):
    return json.loads(result.stdout)


def functions(data):
    return {f["name"]: f["status"] for f in data["functions"]}


# The concrete clients run; generic algorithms and closures run through them.
RUN_TARGETS = {"drina.midpoint", "drina.ascending_lower_bound", "drina.ascending_contains",
               "drina.sort_ascending", "drina.merge_ascending", "drina.parent_of",
               "drina.push_smallest_first", "drina.pop_smallest", "drina.shift_by_67"}


def main_verification(checks, compiler, tools):
    print("yugoc verify: every obligation proved and kernel-checked; 67 runs each", flush=True)
    result = checks.run(verify_args(compiler, tools, ROOT / "yugo.toml", "--verify-json",
                                    "--verify-runs", "67"))
    data = report(result)
    assert data["complete"] and data["trust"] == "lean-kernel", (data["complete"], data["trust"])
    certification = data["certification"]
    assert certification["checked"] == certification["obligations"], certification
    statuses = functions(data)
    assert all(status == "proved" for status in statuses.values()), statuses
    for name in ("drina.lower_bound_by", "drina.insertion_sort_by", "drina.try_merge_by",
                 "drina.heap_try_push", "drina.heap_pop_min", "drina.map_in_place"):
        assert statuses.get(name) == "proved", (name, statuses)
    ran = set()
    for function in data["functions"]:
        runs = function.get("runs", {})
        if not runs.get("requested"):
            continue
        if runs["untestable"]:
            assert "generic" in runs["untestable"] or "closures" in runs["untestable"], function
            continue
        assert runs["passed"] > 0 and runs["failed"] == 0 and runs["inconclusive"] == 0, function
        ran.add(function["name"])
    assert ran == RUN_TARGETS, ran ^ RUN_TARGETS
    return data


def mutate(directory, path, old, new):
    file = directory / path
    text = file.read_text()
    assert old in text, (path, old)
    file.write_text(text.replace(old, new, 1))


# The README's mutation table: (name, file, original, replacement, root, accepted statuses,
# obligation kind expected to fail, runs). "Not proved" rows accept unknown or
# resource-limit: which one appears depends on how far the solver gets within its budgets.
# Rows in REPLAYS also run their counterexample, which must fail when executed.
NOT_PROVED = {"unknown", "resource-limit"}
MUTATIONS = [
    ("merge duplicates the first left value", "src/merge.yugo",
     "try_push_sorted(&merged, a[i], less)", "try_push_sorted(&merged, a[0], less)",
     "drina.try_merge_by", {"unproven", "unknown", "resource-limit"}, None, 1),
    ("midpoint as (lo + hi) / 2", "src/search.yugo", "return lo + (hi - lo) / 2",
     "return (lo + hi) / 2", "drina.midpoint", {"unproven"}, "overflow", 1),
    ("sort inner loop stops one early", "src/sort.yugo",
     "while j > 0 && less(values[j], values[j - 1])",
     "while j > 1 && less(values[j], values[j - 1])", "drina.insertion_sort_by", {"unproven"},
     "invariant-step", 1),
    ("sift_down moves toward the larger child", "src/heap.yugo",
     "if left + 1 < count && less(values[left + 1], values[left]) {",
     "if left + 1 < count && less(values[left], values[left + 1]) {", "drina.sift_down",
     {"unproven"}, None, 1),
    ("try_append failure ignored", "src/merge.yugo",
     "    case .err(_):\n        return false\n", "    case .err(_):\n        return true\n",
     "drina.try_push_sorted", {"unproven"}, "postcondition", 1),
    ("swap-lemma call removed", "src/sort.yugo",
     "            proof {\n                swap_any(unswapped, snapshot(values), MathInt(j) - 1, "
     "MathInt(j),\n                         MathInt(values.count))\n            }\n", "",
     "drina.insertion_sort_by", {"unproven"}, None, 3),
    ("occurrences_step call removed from heap_pop_min", "src/heap.yugo",
     "        occurrences_step(moved, MathInt(count) - 1)\n", "",
     "drina.heap_pop_min", NOT_PROVED, "postcondition", 3),
    ("wrong closure contract at a call site", "src/clients.yugo",
     "    let less = { [] (a: Int, b: Int) -> Bool ensures result == (a < b) in return a < b }\n"
     "    insertion_sort_by(",
     "    let less = { [] (a: Int, b: Int) -> Bool ensures result == (a <= b) in return a <= b }\n"
     "    insertion_sort_by(", "drina.sort_ascending", {"unproven"}, "precondition", 1),
    ("contract assumes allocation succeeds", "src/clients.yugo",
     "    ensures result ==> core.contents(heap).count == core.contents(old(heap)).count + 1\n",
     "    ensures result\n", "drina.push_smallest_first", NOT_PROVED | {"unproven"},
     "postcondition", 1),
]


REPLAYS = {"midpoint as (lo + hi) / 2": "confirmed"}


def mutations(checks, compiler, tools, temp):
    """Each case on a fresh copy of the project, certification off: these are solver
    outcomes."""
    for index, (name, path, old, new, root, accepted, kind, runs) in enumerate(MUTATIONS):
        print(f"Mutation: {name}", flush=True)
        copy = temp / f"mutation-{index}"
        shutil.copytree(ROOT, copy, ignore=shutil.ignore_patterns("build"))
        manifest = copy / "yugo.toml"
        manifest.write_text(manifest.read_text().replace("certify = true", "certify = false"))
        mutate(copy, path, old, new)
        for run in range(runs):
            shutil.rmtree(copy / "build", ignore_errors=True)
            replay = REPLAYS.get(name)
            extra = ["--verify-runs", "8"] if replay else []
            result = checks.run(verify_args(compiler, tools, manifest, "--verify-json",
                                            "--verify-only", root, *extra), status=1)
            data = report(result)
            statuses = functions(data)
            assert statuses.get(root) in accepted, (name, run, statuses.get(root), statuses)
            failed = [o for f in data["functions"] if f["name"] == root
                      for o in f["obligations"] if o["status"] != "proved"]
            if kind:
                assert any(o["kind"] == kind for o in failed), (name, [o["id"] for o in failed])
            if replay:
                replays = [o.get("execution", {}).get("status") for o in failed
                           if o["kind"] == kind]
                assert replay in replays, (name, [o.get("execution") for o in failed])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", default="yugoc")
    parser.add_argument("--z3", default=os.environ.get("YUGO_Z3", "z3"))
    parser.add_argument("--lean", default=os.environ.get("YUGO_LEAN", "lean"))
    parser.add_argument("--timeout", type=float, default=1800)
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
            executable = temp / f"drina-{profile}"
            shutil.copy2(ROOT / "build" / profile / "drina", executable)
            executables.append(executable)
            checks.run([executable], status=67)
        checks.run([compiler, "run", "--manifest-path", manifest, "--interpret"], status=67)
        print("Trace 67 67: interpreter, O0 and O2 agree with the Python oracle", flush=True)
        expected = oracle(67, 67)
        # 67 cases of sorting, heaps and merges exceed the interpreter's default budget.
        checks.run([compiler, "run", "--manifest-path", manifest, "--interpret", "--steps",
                    "100000000", "--", "trace", "67", "67"], stdout=expected)
        for executable in executables:
            checks.run([executable, "trace", "67", "67"], stdout=expected)
        main_verification(checks, compiler, options)
        if not options.skip_mutations:
            mutations(checks, compiler, options, temp)
        print(f"PASS: {checks.count} subprocess checks; seed 67; log: {log_path}", flush=True)


if __name__ == "__main__":
    main()
