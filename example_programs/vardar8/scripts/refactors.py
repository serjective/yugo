#!/usr/bin/env python3
"""Check unchanged handwritten completion proofs across implementation refactors."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--hol4", type=Path, required=True)
    parser.add_argument("--timeout", type=int, default=900)
    args = parser.parse_args()
    compiler = args.compiler.resolve()
    env = dict(os.environ, YUGO_LEAN=str(args.lean.resolve()),
               YUGO_HOL4=str(args.hol4.resolve()), LEAN_NUM_THREADS="2")
    build = ROOT / "build"
    build.mkdir(exist_ok=True)
    original = (ROOT / "src/cpu.yugo").read_text()
    variants = [
        ("sofia_local", original.replace("var index: u8 = 0",
             "let origin: u8 = 0\n    var index: u8 = origin"), True),
        ("edirne_blocks", original.replace("var index: u8 = 0",
             "var origin: u8 = 0\n    if count < 67 { origin = 0 } else { origin = 0 }\n"
             "    var index: u8 = origin"), True),
        ("izmir_wrong_step", original.replace("index = index + 1", "index = index + 2"), False),
    ]
    with tempfile.TemporaryDirectory(prefix="proof-refactors-", dir=build) as directory, \
            (build / "refactors.jsonl").open("w") as log:
        project = Path(directory) / "vardar8"
        shutil.copytree(ROOT, project,
                        ignore=shutil.ignore_patterns("build", ".lake", ".hol", "__pycache__"))
        for name, source, expected in variants:
            assert source != original
            (project / "src/cpu.yugo").write_text(source)
            argv = [str(compiler), "proof", "check", "--backend", "all",
                    "--claim", "Runner:Vardar.runner_completes", "--claim", "Runner:runner_completes",
                    "--manifest-path", str(project / "yugo.toml"),
                    "--verify-proof-timeout-ms", str(args.timeout * 1000)]
            started = time.monotonic()
            result = subprocess.run(argv, env=env, capture_output=True, timeout=args.timeout * 2)
            report = json.loads(result.stdout)
            evidence = build / "refactor-evidence" / name
            evidence.mkdir(parents=True, exist_ok=True)
            (evidence / "cpu.yugo").write_text(source)
            (evidence / "report.json").write_bytes(result.stdout)
            (evidence / "stderr.log").write_bytes(result.stderr)
            for backend in ("lean", "hol4"):
                destination = evidence / backend
                destination.mkdir(exist_ok=True)
                for path in (project / "build/proof" / backend / "check").glob("*"):
                    if path.suffix in (".log", ".json") and path.is_file():
                        shutil.copyfile(path, destination / path.name)
            log.write(json.dumps(dict(case=name, argv=argv, cwd=str(Path.cwd()),
                                      seconds=time.monotonic() - started, exit=result.returncode,
                                      expected=expected, evidence=str(evidence))) + "\n")
            log.flush()
            assert len(report["projects"]) == 2, report
            if expected:
                assert result.returncode == 0 and report["complete"], report
                for backend in report["projects"]:
                    assert backend["checked"] and len(backend["claims"]) == 1, backend
                    claim = backend["claims"][0]
                    assert claim["digest"] == claim["expectedDigest"], claim
            else:
                assert result.returncode != 0 and not report["complete"], report
                for backend in report["projects"]:
                    assert not backend["checked"] and backend["projectErrorCode"] == "E0405", backend
            print(f"{name}: {'checked unchanged proofs and pins' if expected else 'rejected by both provers'}", flush=True)


if __name__ == "__main__":
    main()
