#!/usr/bin/env python3
"""Prepare the pinned HOL4 source checkout for Yugo's raw-article checker.

This disables optional OpenTheory *package* generation, which needs a separate
opentheory executable. It retains the logging kernel and all theory proof builds.
Run before HOL4's configure/build, in a dedicated toolchain checkout.
"""
import argparse
from pathlib import Path
import re
import subprocess

REVISION = "bdc6917eeafd45f1067c08b6061c2243c1b1edb0"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    args = parser.parse_args()
    root = args.checkout.resolve()
    revision = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "HEAD"],
        check=True, capture_output=True, text=True, timeout=10,
    ).stdout.strip()
    if revision != REVISION:
        parser.error(f"expected HOL4 trindemossen-2 ({REVISION}), found {revision}")
    changed = 0
    for path in sorted((root / "src").rglob("Holmakefile")):
        original = path.read_text()
        if ".ot.art" not in original and "opentheory" not in original:
            continue
        updated = re.sub(
            r"(?m)^ifeq\s*\(\$\(KERNELID\),\s*otknl\)\s*$",
            "ifeq ($(YUGO_PACKAGE_ARTICLES),yes)", original,
        )
        if updated != original:
            path.write_text(updated)
            changed += 1
    print(f"Prepared {root}: changed {changed} optional article-package rules.")


if __name__ == "__main__":
    main()
