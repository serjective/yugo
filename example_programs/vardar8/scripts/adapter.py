#!/usr/bin/env python3
"""Check HOL4 proofs across a source rename with only adapter bindings changed."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import tempfile
import time
import tomllib

ROOT = Path(__file__).resolve().parents[1]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def symbol(report, source):
    matches = [item for item in report["symbols"] if item["source"] == source]
    require(len(matches) == 1, f"expected one exported symbol for {source}")
    return matches[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--hol4", type=Path, required=True)
    parser.add_argument("--timeout", type=int, default=900)
    args = parser.parse_args()
    require(args.timeout > 0, "timeout must be positive")
    compiler = args.compiler.resolve()
    env = dict(os.environ, YUGO_HOL4=str(args.hol4.resolve()))
    build = ROOT / "build"
    build.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="proof-adapter-", dir=build) as directory, \
            (build / "adapter.jsonl").open("w") as log:
        project = Path(directory) / "vardar8"
        shutil.copytree(ROOT, project,
                        ignore=shutil.ignore_patterns("build", ".lake", ".hol", "__pycache__"))
        manifest = project / "yugo.toml"
        adapter = project / "proofs/hol4/ImplementationScript.sml"
        original_adapter = adapter.read_text()
        unchanged = {path: path.read_bytes() for path in (project / "proofs").rglob("*")
                     if path.is_file() and path != adapter}
        claims = tomllib.loads(manifest.read_text())["proof"]["hol4"]["claims"]
        require(len(claims) == 10, "expected all ten Vardar HOL4 claims")

        def check_unchanged():
            for path, contents in unchanged.items():
                require(path.read_bytes() == contents,
                        f"unexpected handwritten change: {path.relative_to(project)}")

        def run(case, command):
            evidence = build / "adapter-evidence" / case
            evidence.mkdir(parents=True, exist_ok=True)
            argv = [str(compiler), "proof", command, "--backend", "hol4",
                    "--manifest-path", str(manifest),
                    "--verify-proof-timeout-ms", str(args.timeout * 1000)]
            started = time.monotonic()
            started_wall = time.time()
            timed_out = False
            with (evidence / "report.json").open("wb") as stdout, \
                    (evidence / "stderr.log").open("wb") as stderr:
                child = subprocess.Popen(argv, env=env, stdout=stdout, stderr=stderr,
                                         start_new_session=True)
                try:
                    child.wait(timeout=args.timeout * 2)
                except subprocess.TimeoutExpired:
                    timed_out = True
                    os.killpg(child.pid, signal.SIGKILL)
                    child.wait()
            log.write(json.dumps(dict(case=case, argv=argv, cwd=str(Path.cwd()),
                                      seconds=time.monotonic() - started, exit=child.returncode,
                                      timedOut=timed_out, evidence=str(evidence))) + "\n")
            log.flush()
            for relative in ["src", "proofs/hol4"]:
                shutil.copytree(project / relative, evidence / relative, dirs_exist_ok=True,
                                ignore=shutil.ignore_patterns(".hol"))
            shutil.copyfile(manifest, evidence / "yugo.toml")
            native = evidence / "native"
            if native.exists():
                shutil.rmtree(native)
            native.mkdir()
            if command == "check":
                for path in (project / "build/proof/hol4/check").glob("*"):
                    if path.is_file() and path.suffix in (".log", ".json") and \
                            path.stat().st_mtime >= started_wall:
                        shutil.copyfile(path, native / path.name)
            require(not timed_out, f"{case}: deadline exceeded; see {evidence}")
            report = json.loads((evidence / "report.json").read_text())
            require(len(report["projects"]) == 1, f"{case}: expected one HOL4 project")
            for path in native.glob("*.json"):
                result = json.loads(path.read_text())
                require(not result.get("timedOut", False),
                        f"{case}: timeout is not a proof rejection; see {evidence}")
            result = report["projects"][0]
            check_unchanged()
            return child.returncode, report, result, native

        status, _, baseline, _ = run("sofia_original", "export")
        require(status == 0 and baseline["generated"], "original export failed")
        original_step = symbol(baseline, "vardar8.step")
        # Rename the declaration and every call, including the Yugo test sources.
        for path in (project / "src").rglob("*.yugo"):
            source = path.read_text()
            path.write_text(re.sub(r"\bstep(?=\s*\()", "execute", source))

        status, report, stale, native = run("edirne_stale_adapter", "check")
        require(status != 0 and not report["complete"] and
                stale["projectErrorCode"] == "E0405", "stale adapter was not rejected")
        renamed_step = symbol(stale, "vardar8.execute")
        require(not any(s["source"] == "vardar8.step" for s in stale["symbols"]),
                "old step is still exported")
        old_module = original_step["artifact"].removesuffix("Script.sml")
        new_module = renamed_step["artifact"].removesuffix("Script.sml")
        require(not (project / "build/proof/hol4/generated" /
                     original_step["artifact"]).exists(), "stale generated module survived")
        require(old_module in "".join(p.read_text() for p in native.glob("*.log")),
                "expected stale-module diagnostic")
        print("edirne_stale_adapter: rejected missing generated module", flush=True)

        replacements = [(old_module, new_module),
                        (original_step["name"], renamed_step["name"]),
                        (original_step["interface"], renamed_step["interface"])]
        adapted = original_adapter
        for old, new in replacements:
            require(old != new and old in adapted, f"missing rename binding: {old}")
            adapted = adapted.replace(old, new)
        adapter.write_text(adapted)
        status, report, changed, _ = run("edirne_review_pins", "check")
        require(status != 0 and not report["complete"] and len(changed["claims"]) == 10,
                "adapter edit did not require pin review")
        for claim in changed["claims"]:
            require(claim["status"] == "failed" and
                    claim["reason"] == "reviewed goal digest changed" and
                    re.fullmatch(r"[0-9a-f]{64}", claim["digest"]) and
                    claim["digest"] != claim["expectedDigest"],
                    f"expected only a pin mismatch after kernel checking: {claim['theorem']}")
        print("edirne_review_pins: all ten proofs checked; old pins rejected", flush=True)

        # Fixture-specific review: only the exact source-name substitutions above
        # are allowed. This is not a general accept-current-digests workflow.
        restored = adapter.read_text()
        for old, new in reversed(replacements):
            restored = restored.replace(new, old)
        require(restored == original_adapter, "adapter contains more than the reviewed rename")
        check_unchanged()
        reviewed = {c["theorem"]: c for c in changed["claims"]}
        manifest_text = manifest.read_text()
        for claim in claims:
            current = reviewed[claim["theorem"]]
            require(current["goal"] == claim["goal"] and
                    current["expectedDigest"] == claim["digest"], "unexpected claim binding")
            require(manifest_text.count(claim["digest"]) == 1, "ambiguous goal pin")
            manifest_text = manifest_text.replace(claim["digest"], current["digest"])
        manifest.write_text(manifest_text)
        review = dict(replacements=replacements, claims=changed["claims"],
                      unchanged={str(p.relative_to(project)): hashlib.sha256(data).hexdigest()
                                 for p, data in unchanged.items()})
        (build / "adapter-evidence/pin-review.json").write_text(json.dumps(review, indent=2) + "\n")
        status, report, checked, _ = run("edirne_renamed", "check")
        require(status == 0 and report["complete"] and checked["checked"] and
                len(checked["claims"]) == 10, "renamed proofs failed")
        require(all(c["status"] == "checked" and c["digest"] == c["expectedDigest"]
                    for c in checked["claims"]), "renamed proof pins failed")
        print("edirne_renamed: all ten unchanged proofs checked with reviewed adapter pins", flush=True)

        cpu = project / "src/cpu.yugo"
        source = cpu.read_text()
        require(source.count("case .inc: inc(&cpu)") == 1, "missing dispatcher mutation site")
        # Keep every instruction function reachable, so this tests a failed
        # refinement proof rather than a missing generated-module import.
        cpu.write_text(source.replace("case .inc: inc(&cpu)",
                                      "case .inc: inc(&cpu)\n        inc(&cpu)"))
        status, report, wrong, native = run("izmir_wrong_dispatch", "check")
        require(status != 0 and not report["complete"] and not wrong["checked"] and
                wrong["projectErrorCode"] == "E0405", "incorrect implementation was accepted")
        logs = "".join(path.read_text() for path in native.glob("*.log"))
        require("step_refines" in logs and "Proofs" in logs,
                "expected dispatcher refinement proof failure")
        print("izmir_wrong_dispatch: incorrect implementation rejected", flush=True)


if __name__ == "__main__":
    main()
