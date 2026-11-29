#!/usr/bin/env python3
"""Report which public standard library functions and methods each module's Yugo tests
(stdlib/<module>/tests/*.yugo) never name. The match is by name (`name(`, `.name`,
`name<`), so it is a guide to untested API rather than proof of coverage."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
DECLARATION = re.compile(
    r"^(\s*)public\s+(?:(?:mutating|consuming|static|const|async|unsafe|safe)\s+)*func\s+"
    r"([A-Za-z_][A-Za-z0-9_]*)")
TYPE = re.compile(r"^(?:public\s+)?(?:noncopyable\s+|scoped\s+)*(?:struct|enum|protocol|extension)\s+"
                  r"([A-Za-z_][A-Za-z0-9_]*)")


def public_api(module):
    """(owner, name, file, line) for every public function and method of a module."""
    entries = []
    for path in sorted((ROOT / "stdlib" / module).glob("*.yugo")):
        owner = None
        for number, line in enumerate(path.read_text().splitlines(), start=1):
            declared = TYPE.match(line)
            if declared:
                owner = declared.group(1)
                continue
            if line and not line[0].isspace() and not line.startswith("}"):
                owner = None
            found = DECLARATION.match(line)
            if found:
                indented = bool(found.group(1))
                entries.append((owner if indented else None, found.group(2),
                                path.relative_to(ROOT).as_posix(), number))
    return entries


def named(source, name):
    return re.search(r"(?<![A-Za-z0-9_])" + re.escape(name) + r"\s*[(<]", source) or \
        re.search(r"\." + re.escape(name) + r"(?![A-Za-z0-9_])", source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", help="modules to report (default: all)")
    parser.add_argument("--json", action="store_true", help="print one JSON document")
    parser.add_argument("--summary", action="store_true", help="omit the untested names")
    parser.add_argument("--tests", type=Path,
                        help="read one module's tests from this directory instead")
    arguments = parser.parse_args()
    modules = arguments.modules or sorted(
        p.name for p in (ROOT / "stdlib").iterdir() if p.is_dir() and any(p.glob("*.yugo")))
    report = []
    for module in modules:
        directory = arguments.tests or ROOT / "stdlib" / module / "tests"
        tests = "\n".join(p.read_text() for p in sorted(directory.glob("*.yugo")))
        api = public_api(module)
        untested = [entry for entry in api if not named(tests, entry[1])]
        report.append({
            "module": module,
            "public": len(api),
            "named": len(api) - len(untested),
            "untested": [{"name": (owner + "." if owner else "") + name,
                          "location": f"{path}:{line}"}
                         for owner, name, path, line in untested],
        })
    if arguments.json:
        print(json.dumps(report, indent=2))
        return
    total = sum(entry["public"] for entry in report)
    covered = sum(entry["named"] for entry in report)
    for entry in report:
        share = 100 * entry["named"] / entry["public"] if entry["public"] else 100
        print(f"{entry['module']:8s} {entry['named']:4d}/{entry['public']:<4d} {share:5.1f}%")
        if not arguments.summary:
            for item in entry["untested"]:
                print(f"    {item['name']:40s} {item['location']}")
    print(f"{'total':8s} {covered:4d}/{total:<4d} "
          f"{100 * covered / total if total else 100:5.1f}%")


if __name__ == "__main__":
    main()
