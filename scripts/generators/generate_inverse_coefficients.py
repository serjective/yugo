#!/usr/bin/env python3
"""Derive the inverse-hyperbolic coefficients offline with installed MPFR."""
import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mpfr-prefix', type=Path, default=Path('/opt/homebrew'))
    parser.add_argument('--check', action='store_true')
    arguments = parser.parse_args()
    artifacts = ROOT/'build/inverse-coefficients'
    artifacts.mkdir(parents=True, exist_ok=True)
    executable = artifacts/'generate'
    commands = [['c++', '-std=c++20', '-O2', '-I'+str(arguments.mpfr_prefix/'include'),
                 ROOT/'scripts/math/inverse_coefficients.cpp', '-L'+str(arguments.mpfr_prefix/'lib'),
                 '-lmpfr', '-lgmp', '-o', executable], [executable]]
    results = []
    generated = ''
    for command in commands:
        command = [str(value) for value in command]
        result = subprocess.run(command, capture_output=True, text=True, timeout=120)
        results.append(dict(argv=command, exit=result.returncode, stderr=result.stderr))
        (artifacts/'commands.json').write_text(json.dumps(results, indent=2)+'\n')
        if result.returncode:
            raise RuntimeError(result.stderr)
        generated = result.stdout.rstrip('\n')+'\n'
    target = ROOT/'stdlib/math/inverse_coefficients.yugo'
    if arguments.check:
        if not target.exists() or target.read_text() != generated:
            raise SystemExit('generated inverse-hyperbolic coefficients differ')
    else:
        target.write_text(generated)
    print('Inverse-hyperbolic coefficients '+('verified' if arguments.check else 'generated'))


if __name__ == '__main__':
    main()
