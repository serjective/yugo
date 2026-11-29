#!/usr/bin/env python3
"""Write formatter previews and a reproducible audit without modifying source roots."""

import argparse
import concurrent.futures
import difflib
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time


SKIP_DIRECTORIES = {"build", "private", "vendor", "backup", "backups"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("roots", nargs="+", type=Path)
    parser.add_argument("--compiler", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--exclude", action="append", default=[], type=Path,
                        help="Exact path/subtree, absolute or relative to each root")
    parser.add_argument("--column-limit", type=int, default=100)
    parser.add_argument("--timeout", type=float, default=30)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    roots = [root.resolve() for root in args.roots]
    output = args.output.resolve()
    compiler = args.compiler.resolve()
    if args.jobs < 1 or args.jobs > 16 or args.timeout <= 0:
        parser.error("use 1-16 jobs and a positive timeout")
    if not 20 <= args.column_limit <= 1000:
        parser.error("the column limit must be between 20 and 1000")
    if any(output == root or output.is_relative_to(root) for root in roots):
        parser.error("the output directory must be outside every audited source root")
    if len({root.name for root in roots}) != len(roots):
        parser.error("source roots must have distinct final directory names")
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        parser.error("use a new or empty output directory to avoid stale previews")
    output.mkdir(parents=True, exist_ok=True)
    inventory = []
    exclusions = []
    for root in roots:
        if not root.is_dir():
            parser.error(f"not a source directory: {root}")
        excluded = [Path(os.path.abspath(path if path.is_absolute() else root / path))
                    for path in args.exclude]
        for directory, children, names in os.walk(root, followlinks=False):
            base = Path(directory)
            children[:] = sorted(name for name in children
                                 if not name.startswith(".") and name not in SKIP_DIRECTORIES
                                 and not (base / name).is_symlink()
                                 and not any((base / name).is_relative_to(path) for path in excluded))
            for name in sorted(names):
                path = base / name
                if path.suffix != ".yugo" or name.startswith(".") or path.is_symlink():
                    continue
                if any(path.is_relative_to(item) for item in excluded):
                    exclusions.append(str(path))
                    continue
                original = path.read_bytes()
                inventory.append((path, Path(root.name) / path.relative_to(root),
                                  original, digest(original)))

    def audit(item):
        path, relative, original, original_hash = item
        destination = output / "formatted" / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        commands = []
        row = {"path": str(path), "sha256": original_hash, "bytes_before": len(original)}
        try:
            argv = [str(compiler), "--fmt", f"--column-limit={args.column_limit}", str(path)]
            commands.append(argv)
            start = time.monotonic()
            first = subprocess.run(argv, capture_output=True, timeout=args.timeout)
            row.update(seconds=time.monotonic() - start, status=first.returncode,
                       diagnostics=first.stderr.decode("utf-8", errors="replace"))
            if first.returncode:
                return row
            destination.write_bytes(first.stdout)
            second_argv = argv[:-1] + [str(destination)]
            commands.append(second_argv)
            second = subprocess.run(second_argv, capture_output=True, timeout=args.timeout)
            row.update(changed=first.stdout != original, bytes_after=len(first.stdout),
                       formatted_sha256=digest(first.stdout),
                       idempotent=second.returncode == 0 and second.stdout == first.stdout,
                       repeated_status=second.returncode,
                       repeated_diagnostics=second.stderr.decode("utf-8", errors="replace"))
            before = original.decode("utf-8", errors="replace").splitlines(keepends=True)
            after = first.stdout.decode("utf-8", errors="replace").splitlines(keepends=True)
            row["over_width"] = [
                {"line": number, "columns": len(line.rstrip("\r\n")),
                 "reason": ("comment text is preserved" if "//" in line
                            else "contains a preserved literal; review surrounding layout" if '"' in line
                            else "syntax has no chosen break here; review layout"),
                 "preview": line.rstrip("\r\n")[:160]}
                for number, line in enumerate(after, 1)
                if len(line.rstrip("\r\n")) > args.column_limit
            ]
            if row["changed"]:
                diff_path = output / "diffs" / relative.with_suffix(".diff")
                diff_path.parent.mkdir(parents=True, exist_ok=True)
                with diff_path.open("w") as stream:
                    stream.writelines(difflib.unified_diff(before, after, fromfile=str(path),
                                                          tofile=str(destination)))
        except subprocess.TimeoutExpired:
            row.update(status="timeout", diagnostics=f"exceeded {args.timeout} seconds")
        finally:
            row["commands"] = commands
        return row

    started = time.monotonic()
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        rows = list(pool.map(audit, inventory))
    source_changes = [str(path) for path, _, _, expected in inventory
                      if not path.exists() or digest(path.read_bytes()) != expected]
    failed = [row for row in rows if row.get("status") != 0 or not row.get("idempotent")]
    summary = {"files": len(rows), "changed": sum(bool(row.get("changed")) for row in rows),
               "failures": len(failed), "source_changes": source_changes,
               "over_width_lines": sum(len(row.get("over_width", [])) for row in rows),
               "seconds": time.monotonic() - started}
    report = {"compiler": str(compiler), "compiler_sha256": digest(compiler.read_bytes()),
              "roots": list(map(str, roots)), "column_limit": args.column_limit,
              "exclusions": exclusions, "exclude_paths": list(map(str, args.exclude)),
              "summary": summary, "files": rows}
    (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    return 1 if failed or source_changes else 0


if __name__ == "__main__":
    raise SystemExit(main())
