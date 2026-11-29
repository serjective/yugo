#!/usr/bin/env python3
"""Check executable language features against runtime and both provers."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
SOURCE = """import core
func izmir<const N: Int>() -> Int { return N }
func skopje(_ input: borrowing [u8; 4]) -> u8 {
    let bytes = core.read_span(input)
    return bytes[izmir<1>()..<izmir<3>()][0]
}
func edirne(_ n: u8) -> u8 {
    if n == 0 { return 67 }
    return edirne(n - 1)
}
func belgrade(_ n: u8) -> Bool {
    if n == 0 { return true }
    return sofia(n - 1) != 0
}
func sofia(_ n: u8) -> u8 {
    if n == 0 { return 0 }
    if belgrade(n - 1) { return 1 }
    return 0
}
func vardar(_ n: u8) -> u8 { become vardar(n) }
func tuzla(_ n: u8) -> u8 {
    if n == 0 {
        let empty: [u8; 0] = []
        return core.read_span(empty)[0]
    }
    return tuzla(n - 1)
}
@test func kotor_reaches_a_bounds_trap() { _ = tuzla(2) }
func main() -> Int {
    let bytes: [u8; 4] = [17, 67, 31, 43]
    if skopje(bytes) != 67 { return 10 }
    if edirne(67) != 67 { return 11 }
    if !belgrade(0) || belgrade(67) || sofia(2) != 0 || sofia(67) != 1 { return 12 }
    return 0
}
"""

MANIFEST = """[package]
name = "balkan"
version = "0.1.0"
kind = "executable"
yugo = "0.1"
[profile.release]
optimization = 2
overflow-checks = true
[proof]
roots = ["balkan.skopje", "balkan.edirne", "balkan.belgrade", "balkan.sofia", "balkan.vardar", "balkan.tuzla"]
[proof.lean]
project = "proofs/lean"
claims = [{ theorem = "Proofs:agrees", goal = "Goals:agrees_goal" }]
[proof.hol4]
project = "proofs/hol4"
claims = [{ theorem = "Proofs:agrees", goal = "Goals:agrees_goal" }]
"""


def run(argv, cwd, expected=0):
    result = subprocess.run([str(arg) for arg in argv], cwd=cwd, text=True,
                            capture_output=True, timeout=240)
    if result.returncode != expected:
        raise RuntimeError(f"{argv} exited {result.returncode}, expected {expected}\n"
                           f"{result.stderr[-4500:] or result.stdout[-4500:]}")
    return result.stdout, result.stderr


def runtime(compiler, project, expected):
    run([compiler, "run", "--interpret"], project, expected)
    run([compiler, "run"], project, expected)
    run([compiler, "run", "--release"], project, expected)


def prover_sources(project, backend, symbols):
    sample = [
        ("skopje", 67, "[17#8, 67#8, 31#8, 43#8]", "[17w;67w;31w;43w]", "67#8", "67w"),
        ("edirne", 240, "67#8", "67w", "67#8", "67w"),
        ("belgrade", 240, "67#8", "67w", "false", "F"),
        ("sofia", 240, "67#8", "67w", "1#8", "1w"),
    ]
    directory = project / "proofs" / backend
    if backend == "lean":
        claims = [f"y_balkan_2e{name}_exec {fuel} {a} = .ok {v}"
                  for name, fuel, a, _, v, _ in sample]
        claims += ["y_balkan_2etuzla_exec 67 2#8 = .trap 5",
                   "y_balkan_2eedirne_exec 1 67#8 = .exhausted"]
        claims += [f"y_balkan_2evardar_exec {fuel} 67#8 = .exhausted" for fuel in (0, 1, 67)]
        (directory / "Goals.lean").write_text("import YugoExport\ndef agrees_goal : Prop :=\n  " +
                                             " ∧\n  ".join(claims) + "\n")
        (directory / "Proofs.lean").write_text(
            "import Goals\nset_option maxRecDepth 16384\nset_option maxHeartbeats 2000000\n"
            "theorem agrees : agrees_goal := by unfold agrees_goal; decide\n")
        return

    claims = [f"y_balkan_2e{name}_exec {fuel} {a} = YgxOk {v}"
              for name, fuel, _, a, _, v in sample]
    claims += ["y_balkan_2etuzla_exec 67 2w = YgxTrap 5",
               "y_balkan_2eedirne_exec 1 67w = YgxExhausted"]
    claims += [f"y_balkan_2evardar_exec {fuel} 67w = YgxExhausted" for fuel in (0, 1, 67)]
    (directory / "GoalsScript.sml").write_text(
        'open HolKernel Parse boolLib bossLib wordsTheory YugoExecTheory YugoExportTheory;\n'
        'val _ = new_theory "Goals";\nDefinition agrees_goal_def:\n  agrees_goal <=>\n  ' +
        " /\\\n  ".join(claims) + '\nEnd\nval _ = export_theory();\n')
    modules = sorted({Path(s["artifact"]).stem.removesuffix("Script") for s in symbols})
    rules = [s["name"] + "_def" for s in symbols] + [s["interface"] + "_def" for s in symbols]
    rules += ["ygx_" + p + "_def" for p in
              ("bind", "value", "fits", "checked", "sub", "get", "slice_read")]
    recursive = {"y_balkan_2e" + n + "_exec" for n in ("edirne", "belgrade", "sofia", "vardar", "tuzla")}
    rules += ["numerals " + s["name"] + ("_eval_equations" if s["interface"] in recursive else "_eval_def")
              for s in symbols]
    (directory / "ProofsScript.sml").write_text(
        "open HolKernel Parse boolLib bossLib GoalsTheory YugoExecTheory " +
        " ".join(m + "Theory" for m in modules) + ";\n"
        'val _ = new_theory "Proofs";\nval cs = wordsLib.words_compset ();\n'
        "val _ = intReduce.add_int_compset cs;\nval _ = integer_wordLib.add_integer_word_compset cs;\n"
        "val _ = List.app (computeLib.add_datatype_info cs) (List.filter (fn info => "
        'let val (thy, _) = TypeBasePure.ty_name_of info in thy = "YugoExec" end) (TypeBase.elts ()));\n'
        "fun numerals th = LIST_CONJ (map (numLib.SUC_RULE o GEN_ALL) (CONJUNCTS (SPEC_ALL th)));\n"
        "val _ = computeLib.add_thms [" + ", ".join(rules) + "] cs;\n"
        "Theorem agrees: agrees_goal\nProof\n  ONCE_REWRITE_TAC [agrees_goal_def] >>\n"
        "  CONV_TAC (computeLib.CBV_CONV cs)\nQED\nval _ = export_theory();\n")


def prepare_danube_mutation(compiler, danube, modes):
    shutil.copytree(ROOT / "example_programs" / "danube_header", danube,
                    ignore=shutil.ignore_patterns("build", ".lake", ".hol"))
    decoder = danube / "src" / "decoder.yugo"
    original = "let header: [u8; 4] = [bytes[0], bytes[1], bytes[2], bytes[3]]"
    source = decoder.read_text()
    if source.count(original) != 1:
        raise RuntimeError("could not locate the read-span header")
    decoder.write_text(source.replace(original, original.replace("bytes[3]", "bytes[2]")))
    for mode in modes:
        output, errors = run([compiler, "test", *mode, "edirne_reads_only_the_header_of_a_span"],
                             danube, 101)
        if "expect_equal failed: left 0, right 67" not in output + errors:
            raise RuntimeError(f"missing decoder counterexample\n{output}\n{errors}")


def check_maritsa(project, compiler, check, modes):
    shutil.copytree(ROOT / "example_programs" / "maritsa_span", project,
                    ignore=shutil.ignore_patterns("build", ".lake", ".hol"))
    for mode in modes:
        run([compiler, "test", *mode], project)
    run(check, project)

    fill = project / "src" / "fill.yugo"
    source = fill.read_text()
    if source.count("at: 2)") != 1:
        raise RuntimeError("could not locate the writable span split")
    fill.write_text(source.replace("at: 2)", "at: 1)"))
    for mode in modes:
        output, errors = run([compiler, "test", *mode], project, 101)
        if "expect_equal failed: left 67, right 31" not in output + errors:
            raise RuntimeError(f"missing frame counterexample\n{output}\n{errors}")
    report, errors = run(check, project, 1)
    projects = json.loads(report)["projects"]
    if len(projects) != 2 or any(p["checked"] for p in projects):
        raise RuntimeError(f"a prover accepted the writable span mutation\n{report}\n{errors}")
    if "Proofs.lean" not in errors or "Failed to prove theorem fill_refines" not in errors:
        raise RuntimeError(f"unexpected writable span proof failure\n{errors}")


def check_dobruca(project, compiler, check, modes):
    shutil.copytree(ROOT / "example_programs" / "dobruca_out", project,
                    ignore=shutil.ignore_patterns("build", ".lake", ".hol"))
    for mode in modes:
        run([compiler, "test", *mode], project)
    run(check, project)

    assemble = project / "src" / "assemble.yugo"
    source = assemble.read_text()
    if source.count("if !izin {") != 1:
        raise RuntimeError("could not locate the out constructor's failure branch")
    assemble.write_text(source.replace("if !izin {", "if izin {"))
    for mode in modes:
        output, errors = run([compiler, "test", *mode], project, 101)
        for reason in ("Dobruca returned an error on success",
                       "Dobruca returned a record on failure"):
            if reason not in output + errors:
                raise RuntimeError(f"missing out constructor counterexample\n{output}\n{errors}")
    report, errors = run(check, project, 1)
    projects = json.loads(report)["projects"]
    if len(projects) != 2 or any(p["checked"] for p in projects):
        raise RuntimeError(f"a prover accepted the out constructor mutation\n{report}\n{errors}")
    if "Proofs.lean" not in errors or "Failed to prove theorem assemble_refines" not in errors:
        raise RuntimeError(f"unexpected out constructor proof failure\n{errors}")


def check_region(project, compiler, check, modes, *, example, stem, mutation, failure):
    shutil.copytree(ROOT / "example_programs" / example, project,
                    ignore=shutil.ignore_patterns("build", ".lake", ".hol"))
    for mode in modes:
        run([compiler, "test", *mode], project)
    run(check, project)

    program = project / "src" / f"{stem}.yugo"
    source = program.read_text()
    before, after = mutation
    if source.count(before) != 1:
        raise RuntimeError(f"could not locate the {example} mutation site")
    program.write_text(source.replace(before, after))
    for mode in modes:
        output, errors = run([compiler, "test", *mode], project, 101)
        if failure not in output + errors:
            raise RuntimeError(f"missing {example} counterexample\n{output}\n{errors}")
    report, errors = run(check, project, 1)
    projects = json.loads(report)["projects"]
    if len(projects) != 2 or any(p["checked"] for p in projects):
        raise RuntimeError(f"a prover accepted the {example} mutation\n{report}\n{errors}")
    if "Proofs.lean" not in errors or f"Failed to prove theorem {stem}_refines" not in errors:
        raise RuntimeError(f"unexpected {example} proof failure\n{errors}")


def check_read_spans_and_recursion(project, compiler, lean, check, modes):
    path = project / "src" / "coverage.yugo"
    path.parent.mkdir()
    path.write_text(SOURCE)
    (project / "yugo.toml").write_text(MANIFEST)
    runtime(compiler, project, 0)
    for mode in modes:
        output, errors = run([compiler, "test", *mode, "kotor_reaches_a_bounds_trap"],
                             project, 101)
        if "span index out of bounds" not in output + errors:
            raise RuntimeError(f"missing bounds trap\n{output}\n{errors}")
    for backend in ("lean", "hol4"):
        report, _ = run([compiler, "proof", "init", "--backend", backend], project)
        prover_sources(project, backend, json.loads(report)["projects"][0]["symbols"])
    run([lean.parent / "lake", "update"], project / "proofs" / "lean")
    run(check, project)
    for original, changed, result in (("return N", "return N - 1", 10),
                                      ("return 67 }", "return 66 }", 11)):
        path.write_text(SOURCE.replace(original, changed, 1))
        runtime(compiler, project, result)
        report, errors = run(check, project, 1)
        projects = json.loads(report)["projects"]
        if len(projects) != 2 or any(p["checked"] for p in projects):
            raise RuntimeError(f"a prover accepted the mutation: {changed}\n{report}\n{errors}")
        if "Proofs.lean" not in errors or "Failed to prove theorem agrees" not in errors:
            raise RuntimeError(f"unexpected failure checking {changed}\n{errors}")

    danube = project / "danube"
    prepare_danube_mutation(compiler, danube, modes)
    _, errors = run(check, danube, 1)
    if "SpanProofs.lean" not in errors or "Failed to prove theorem span_run" not in errors:
        raise RuntimeError(f"unexpected decoder proof failure\n{errors}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("compiler", "lean", "hol4"):
        parser.add_argument("--" + arg, required=True, type=lambda s: Path(s).resolve())
    fixture = parser.add_mutually_exclusive_group()
    fixture.add_argument("--writable-span", dest="fixture", action="store_const", const="maritsa",
                         help="check only Maritsa")
    fixture.add_argument("--out-parameters", dest="fixture", action="store_const", const="dobruca",
                         help="check only Dobruca")
    fixture.add_argument("--fixed-region", dest="fixture", action="store_const", const="tundzha",
                         help="check only Tundzha")
    fixture.add_argument("--subregion", dest="fixture", action="store_const", const="struma",
                         help="check only Struma")
    fixture.add_argument("--growable-region", dest="fixture", action="store_const", const="morava",
                         help="check only Morava")
    args = parser.parse_args()
    modes = ([], ["--interpret"], ["--release"])
    check = [args.compiler, "proof", "check", "--backend", "all",
             "--verify-lean", args.lean, "--verify-hol4", args.hol4]
    with tempfile.TemporaryDirectory(prefix="proof-features-", dir=ROOT / "build") as directory:
        project = Path(directory)
        if args.fixture is None:
            previous = project / "read-spans-and-recursion"
            previous.mkdir()
            check_read_spans_and_recursion(previous, args.compiler, args.lean, check, modes)
        if args.fixture in (None, "maritsa"):
            check_maritsa(project / "maritsa", args.compiler, check, modes)
        if args.fixture in (None, "dobruca"):
            check_dobruca(project / "dobruca", args.compiler, check, modes)
        if args.fixture in (None, "tundzha"):
            check_region(project / "tundzha", args.compiler, check, modes,
                         example="tundzha_region", stem="measure",
                         mutation=("[UInt; 6] = [0; 6]", "[UInt; 5] = [0; 5]"),
                         failure="Tundzha lost the exact-fit allocation")
        if args.fixture in (None, "struma"):
            check_region(project / "struma", args.compiler, check, modes,
                         example="struma_scratch", stem="reclaim",
                         mutation=("[UInt; 14] = [0; 14]", "[UInt; 13] = [0; 13]"),
                         failure="Struma lost the scratch allocation")
        if args.fixture in (None, "morava"):
            check_region(project / "morava", args.compiler, check, modes,
                         example="morava_growth", stem="reserve",
                         mutation=("        let reclaimed:",
                                   "        _ = morava.new(reuse)\n        let reclaimed:"),
                         failure="Morava lost the first chunk's exact fit")
    print("Both provers checked the feature fixtures and rejected the runtime-confirmed mutations.")


if __name__ == "__main__":
    main()
