#!/usr/bin/env python3
"""Standalone JSON example checks; Python standard library only, no compiler suite hooks."""

import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
LIBRARY = ROOT / "lib/json"
WARNING = "-Wno-ignored-manifest-section"


@dataclass(frozen=True)
class Number:
    spelling: str


@dataclass(frozen=True)
class Object:
    pairs: tuple


def reject_constant(value):
    raise ValueError(f"non-JSON constant: {value}")


def oracle(source):
    # Hooks preserve the complete numeric token and ordered duplicate members.
    value = json.loads(source.decode("utf-8"), parse_int=Number, parse_float=Number,
                       parse_constant=reject_constant,
                       object_pairs_hook=lambda pairs: Object(tuple(pairs)))

    def validate_unicode(item):
        if isinstance(item, str):
            item.encode("utf-8")  # Match this library's rejection of unpaired surrogates.
        elif isinstance(item, Object):
            for key, child in item.pairs:
                validate_unicode(key)
                validate_unicode(child)
        elif isinstance(item, list):
            for child in item:
                validate_unicode(child)

    validate_unicode(value)
    return value


def encode(value, compact, depth=0):
    if isinstance(value, Number):
        return value.spelling
    if isinstance(value, (Object, list)):
        is_object = isinstance(value, Object)
        items = value.pairs if is_object else value
        opening, closing = ("{", "}") if is_object else ("[", "]")
        if not items:
            return opening + closing
        children = []
        for item in items:
            prefix = ""
            if is_object:
                key, item = item
                prefix = json.dumps(key, ensure_ascii=False) + (":" if compact else ": ")
            children.append(prefix + encode(item, compact, depth + 1))
        if compact:
            return opening + ",".join(children) + closing
        indent = "  " * (depth + 1)
        return opening + "\n" + indent + (",\n" + indent).join(children) + "\n" + "  " * depth + closing
    return json.dumps(value, ensure_ascii=False, allow_nan=False)


def generate(rng, depth=0):
    choices = [None, True, False, "", "İzmir", "a\0b", "\b\f\n\r\t", "😀", "é", "e\u0301",
               Number("67"), Number("-0"), Number("1.2300"), Number("1E+400"),
               Number("-1e-9999"), Number("184467440737095516160000000000067")]
    kind = rng.randrange(5) if depth < 4 else 0
    if kind == 1:
        return [generate(rng, depth + 1) for _ in range(rng.randrange(5))]
    if kind == 2:
        return Object(tuple((rng.choice(["a", "a", "İzmir", "", "\0", "😀"]),
                             generate(rng, depth + 1)) for _ in range(rng.randrange(5))))
    return rng.choice(choices)


class Checks:
    def __init__(self, timeout, log):
        self.timeout = timeout
        self.log = log
        self.count = 0

    def run(self, args, *, source=b"", cwd=None, status=0, stdout=None, clean_stderr=False):
        args = [str(arg) for arg in args]
        start = time.monotonic()
        result = subprocess.run(args, input=source, capture_output=True, cwd=cwd,
                                timeout=self.timeout)
        self.count += 1
        entry = {"args": args, "cwd": str(cwd) if cwd else None,
                 "seconds": round(time.monotonic() - start, 3), "status": result.returncode,
                 "input_bytes": len(source), "stdout_bytes": len(result.stdout),
                 "stderr": result.stderr.decode("utf-8", errors="replace")}
        if len(args) > 1 and args[1] == "test":
            entry["stdout"] = result.stdout.decode("utf-8", errors="replace")
        self.log.write(json.dumps(entry, ensure_ascii=False) + "\n")
        self.log.flush()
        assert result.returncode == status, (entry, result.stdout[:4000])
        if stdout is not None:
            assert result.stdout == stdout, (args, source[:200], stdout[:200], result.stdout[:200])
        if clean_stderr:
            assert not result.stderr, entry
        return result


# The verified scanner and text layer (README, "Verification"). Execution checks do not
# build these parameter types yet: the reason each such function is untestable.
VERIFIED = {"json.failure", "json.location", "json.skip_space", "json.at_failure",
            "json.scalar_length", "json.hex_digit", "json.hex_quad", "json.escape_scalar",
            "json.is_digit", "json.number_digits", "json.number_token", "json.literal_token",
            "json.hex_char", "json.escape_byte", "json.stored_text", "json.append_text",
            "json.append_scalar", "json.string_token", "json.new_document", "json.parse_value",
            "json.push_container", "json.parse_child", "json.parse_containers", "json.parse"}
UNTESTABLE = {"json.literal_token": "StaticString", "json.stored_text": "text.View",
              "json.string_token": "text.View", "json.append_text": "private fields",
              "json.append_scalar": "private fields", "json.parse_value": "text.View",
              "json.push_container": "private fields", "json.parse_child": "text.View",
              "json.parse_containers": "text.View"}
MODEL_BINDINGS = {
    "JsonByteFunctions": {"is_digit", "hex_digit", "scalar_length", "hex_char", "escape_byte"},
    "JsonCursorScanners": {"skip_space", "hex_quad", "escape_scalar", "number_digits",
                           "number_token", "literal_token"},
    "JsonPoolFunctions": {"append_text", "append_scalar"},
    "JsonParser": {"parse"},
}


def verification(checks, compiler, z3):
    print("Verified scanners, text and parser: proofs and 67 execution checks each", flush=True)
    result = checks.run([compiler, "verify", "--manifest-path", LIBRARY / "yugo.toml",
                         "--verify-solver", z3, "--verify-json", "--verify-runs", "67"])
    data = json.loads(result.stdout)
    (ROOT / "build/verification-main.json").write_bytes(result.stdout)
    assert data["complete"], data["errorCode"]
    assert data["schemaVersion"] == 4, data["schemaVersion"]
    functions = {f["name"]: f for f in data["functions"]}
    assert VERIFIED <= functions.keys(), VERIFIED - functions.keys()
    for name in VERIFIED:
        function = functions[name]
        assert function["status"] == "proved", function
        runs = function["runs"]
        if name in UNTESTABLE:
            assert UNTESTABLE[name] in runs["untestable"], (name, runs)
        else:
            assert runs["passed"] > 0 and runs["failed"] == 0, (name, runs)
            assert runs["inconclusive"] == 0 and not runs["untestable"], (name, runs)
    for refinement, names in MODEL_BINDINGS.items():
        for name in names:
            assert functions[f"json.{name}"]["refinement"] == f"json.{refinement}", name


def proof_mutations(checks, compiler, z3, directory):
    """Each isolated, well-typed implementation error must be refuted, not time out."""
    print("DSL contracts: reject eight implementation mutations", flush=True)
    mutations = [
        ("digits-stop-early", "tokens.yugo", "number_digits", "cursor += 1",
         "cursor += 1\n        return .ok(())"),
        ("literal-rejects-match", "tokens.yugo", "literal_token",
         "cursor == input.count || input[cursor] != bytes[index]", "index >= 0"),
        ("escape-wrong-scalar", "tokens.yugo", "escape_scalar",
         "return .ok(UInt('\\n'))", "return .ok(UInt(67))"),
        ("hex-accepts-invalid", "tokens.yugo", "hex_digit", "return .none", "return .some(0)"),
        ("text-limit-error-code", "tokens.yugo", "append_text",
         "code: .text_limit", "code: .allocation"),
        ("scalar-wrong-encoding", "tokens.yugo", "append_scalar", "Char(scalar)", "Char(67)"),
        ("escape-missing-backslash", "format.yugo", "escape_byte",
         "bytes: [b'\\\\', b'\"'", "bytes: [b'/', b'\"'"),
        ("parse-wrong-limit-error", "parser.yugo", "parse",
         "failure(.invalid_limits, 0, 0)", "failure(.allocation, 0, 0)"),
    ]
    reports = ROOT / "build/verification-mutations"
    reports.mkdir(exist_ok=True)
    for label, filename, function, before, after in mutations:
        package = directory / label
        (package / "src").mkdir(parents=True)
        shutil.copy2(LIBRARY / "yugo.toml", package / "yugo.toml")
        for path in (LIBRARY / "src").glob("*.yugo"):
            if not path.name.endswith(".test.yugo"):
                shutil.copy2(path, package / "src" / path.name)
        path = package / "src" / filename
        source = path.read_text()
        start = source.index(f"func {function}(")
        end = source.find("\nfunc ", start + 1)
        end = len(source) if end < 0 else end
        body = source[start:end]
        assert body.count(before) == 1, (label, body.count(before))
        path.write_text(source[:start] + body.replace(before, after, 1) + source[end:])
        result = checks.run([compiler, "verify", "--manifest-path", package / "yugo.toml",
                             "--verify-solver", z3, "--verify-json",
                             "--verify-only", f"json.{function}"], status=1)
        (reports / f"{label}.json").write_bytes(result.stdout)
        data = json.loads(result.stdout)
        assert not data["complete"] and data["errorCode"] == "E0402", (label, data)
        target = next(f for f in data["functions"] if f["name"] == f"json.{function}")
        failures = [(o["id"], o["status"], o["reason"]) for o in target["obligations"]
                    if o["status"] != "proved"]
        assert target["status"] == "unproven", (label, failures)
        assert any(o["status"] == "unproven" and not o["reason"]
                   and o["kind"] == "postcondition"
                   for o in target["obligations"]), (label, failures)


def command(compiler, action, package, profile, *extra):
    return [compiler, action, "--manifest-path", package / "yugo.toml",
            f"--profile={profile}", WARNING, *extra]


def compile_fail(checks, compiler, directory):
    probe = directory / "borrows"
    (probe / "src").mkdir(parents=True)
    (probe / "yugo.toml").write_text(
        '[package]\nname="borrow_probe"\nversion="0.1.0"\nkind="executable"\nyugo="0.1"\n'
        '[dependencies]\njson={path=' + json.dumps(str(LIBRARY)) + ',effects=[]}\n')
    for fixture in sorted((ROOT / "fixtures/compile_fail").glob("*.yugo")):
        (probe / "src/main.yugo").write_bytes(fixture.read_bytes())
        expected = "E0211" if fixture.stem.startswith("consume_") else "E0218"
        for profile in ("debug", "release"):
            result = checks.run(command(compiler, "check", probe, profile, "--diagnostics=json"),
                                status=1)
            diagnostics = json.loads(result.stderr)
            assert any(item["code"] == expected for item in diagnostics["diagnostics"]), diagnostics


def cli_contract(checks, executable, directory):
    source = b'{"a":[67,{},[]],"a":1E+400,"nul":"\\u0000"}'
    value = oracle(source)
    for args, compact in [([], False), (["-"], False), (["--compact"], True)]:
        checks.run([executable, *args], source=source,
                   stdout=(encode(value, compact) + "\n").encode(), clean_stderr=True)
    checks.run([executable, "--check"], source=source, stdout=b"", clean_stderr=True)
    help_result = checks.run([executable, "--help"], clean_stderr=True)
    assert b"Usage: json_tool" in help_result.stdout
    for args in (["--compact", "--check"], ["--check", "--compact"], ["one", "two"],
                 ["--unknown"], ["-x"], [""]):
        result = checks.run([executable, *args], source=source, status=2, stdout=b"")
        assert b"--help" in result.stderr
    path = directory / "İzmir.json"
    path.write_bytes(source)
    checks.run([executable, "--compact", path],
               stdout=(encode(value, True) + "\n").encode(), clean_stderr=True)
    hyphen_path = directory / "--compact"
    hyphen_path.write_bytes(source)
    checks.run([executable, "--", "--compact"], cwd=directory,
               stdout=(encode(value, False) + "\n").encode(), clean_stderr=True)
    checks.run([executable, directory / "missing.json"], status=1, stdout=b"")
    assert path.read_bytes() == source and hyphen_path.read_bytes() == source
    result = checks.run([executable], source=b'[\n  "\xc4\xb0",\n]', status=1, stdout=b"")
    assert b"3:1: JSON1001" in result.stderr
    result = checks.run([executable], source=b'[\n67', status=1, stdout=b"")
    assert b"2:3: JSON1005" in result.stderr and b"related location 1:1" in result.stderr
    # Real stdin I/O honors the default cap before parsing or writing.
    checks.run([executable, "--check"], source=b" " * (16777216 + 1), status=1, stdout=b"")


def corpus(checks, executable, count):
    rng = random.Random(67)
    inputs = [b'"\\uD83D\\uDE00"', b'{"a":67,"\\u0061":-0}',
              b'["\\/","\\u0000","\\u001f",-1e-9999]', b'" !"']
    inputs.extend(encode(generate(rng), rng.choice([True, False])).encode() for _ in range(count))
    for source in inputs:
        value = oracle(source)
        for compact in (False, True):
            args = [executable, "--compact"] if compact else [executable]
            expected = (encode(value, compact) + "\n").encode()
            actual = checks.run(args, source=source, stdout=expected, clean_stderr=True).stdout
            assert oracle(actual) == value
            checks.run(args, source=actual, stdout=expected, clean_stderr=True)
    malformed = [b"", b" ", b"[1,]", b'{"a":1,}', b"01", b"1.", b"1e+", b"-", b"+1",
                 b"NaN", b"Infinity", b"/*x*/null", b"null false", b"\xef\xbb\xbfnull",
                 b'"\\uD800"', b'"\\uDC00"', b'"\\uD800\\u0041"', b'"\\x"', b'"\x00"',
                 b'"\xc0\xaf"', b'"\xed\xa0\x80"', b'"\xf4\x90\x80\x80"', b"null\xff"]
    for source in malformed:
        result = checks.run([executable], source=source, status=1, stdout=b"")
        assert b"JSON" in result.stderr
    boundary = b"[" * 128 + b"67" + b"]" * 128
    checks.run([executable, "--compact"], source=boundary, stdout=boundary + b"\n", clean_stderr=True)
    checks.run([executable], source=b"[" + boundary + b"]", status=1, stdout=b"")
    # Truncated prefixes and byte mutations can themselves be valid JSON. Ask the oracle.
    seed = b'{"a":[67,-0,true,false,null,"\\u0130",{"a":1E+400}],"a":"Izmir"}'
    mutations = [seed[:end] for end in range(len(seed) + 1)]
    for _ in range(count * 2):
        changed = bytearray(seed)
        changed[rng.randrange(len(changed))] = rng.randrange(256)
        mutations.append(bytes(changed))
    for source in mutations:
        try:
            value = oracle(source)
        except (ValueError, UnicodeError):
            checks.run([executable, "--compact"], source=source, status=1, stdout=b"")
        else:
            checks.run([executable, "--compact"], source=source,
                       stdout=(encode(value, True) + "\n").encode(), clean_stderr=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", default="yugoc")
    parser.add_argument("--frontend", help="optional frontend-only yugoc for both profiles")
    parser.add_argument("--cases", type=int, default=67)
    parser.add_argument("--timeout", type=float, default=120)
    parser.add_argument("--z3", default=os.environ.get("YUGO_Z3", "z3"),
                        help="Z3 4.15.4 for the verification step (skipped when not found)")
    options = parser.parse_args()
    if options.cases < 0 or options.timeout <= 0:
        parser.error("cases must be nonnegative and timeout must be positive")

    def compiler_path(value):
        found = shutil.which(value)
        if not found:
            parser.error(f"compiler not found: {value}")
        return Path(found).resolve()

    compiler = compiler_path(options.compiler)
    frontend = compiler_path(options.frontend) if options.frontend else None
    (ROOT / "build").mkdir(exist_ok=True)
    log_path = ROOT / "build/validation.jsonl"
    with log_path.open("w") as log, tempfile.TemporaryDirectory(prefix="validate-", dir=ROOT / "build") as temp:
        directory = Path(temp)
        checks = Checks(options.timeout, log)
        executables = []
        for profile in ("debug", "release"):
            print(f"Checking and interpreting both packages: {profile}", flush=True)
            for package in (LIBRARY, ROOT):
                checks.run(command(compiler, "check", package, profile))
                checks.run(command(compiler, "test", package, profile, "--interpret"))
            for optimization in ("-O0", "-O2"):
                print(f"Native tests and CLI: {profile} {optimization}", flush=True)
                for package in (LIBRARY, ROOT):
                    checks.run(command(compiler, "test", package, profile, optimization))
                checks.run(command(compiler, "build", ROOT, profile, optimization))
                executable = directory / f"json_tool-{profile}-{optimization[1:]}"
                shutil.copy2(ROOT / "build" / profile / "json_tool", executable)
                executables.append(executable)
                cli_contract(checks, executable, directory)
        print("Borrow compile-fail fixtures and seeded oracle corpus", flush=True)
        compile_fail(checks, compiler, directory)
        corpus(checks, executables[-1], options.cases)
        z3 = shutil.which(options.z3)
        if z3:
            verification(checks, compiler, z3)
            proof_mutations(checks, compiler, z3, directory / "proof-mutations")
        else:
            print(f"Verification skipped: Z3 not found ({options.z3}); pass --z3", flush=True)
        if frontend:
            compile_fail(checks, frontend, directory / "frontend")
            for profile in ("debug", "release"):
                print(f"Frontend checks and interpretation: {profile}", flush=True)
                for package in (LIBRARY, ROOT):
                    checks.run(command(frontend, "check", package, profile))
                    checks.run(command(frontend, "test", package, profile, "--interpret"))
        # Representative CLI byte parity across all native and interpreter configurations.
        parity_inputs = [b'{"a":[67,{},[]],"a":1E+400,"s":"\\uD83D\\uDE00"}', b'"\\u0000"', b'-0']
        for source in parity_inputs:
            for compact in (False, True):
                args = ["--compact"] if compact else []
                expected = (encode(oracle(source), compact) + "\n").encode()
                for executable in executables:
                    checks.run([executable, *args], source=source, stdout=expected, clean_stderr=True)
                for selected in [compiler] + ([frontend] if frontend else []):
                    for profile in ("debug", "release"):
                        checks.run(command(selected, "run", ROOT, profile, "--interpret", "--steps",
                                           "50000000", "--", *args),
                                   source=source, stdout=expected, clean_stderr=True)
        print(f"PASS: {checks.count} subprocess checks; seed 67; log: {log_path}", flush=True)


if __name__ == "__main__":
    main()
