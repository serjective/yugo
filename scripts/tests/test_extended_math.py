#!/usr/bin/env python3
"""Validate extended math against installed MPFR, offline, at native O0 and O2."""
import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, default=ROOT/'build/release')
    parser.add_argument('--mpfr-prefix', type=Path, default=Path('/opt/homebrew'))
    parser.add_argument('--samples', type=int, default=100000)
    parser.add_argument('--optimizations', nargs='+', choices=['O0', 'O2'], default=['O0', 'O2'],
                        help='native optimization levels to validate (default: both)')
    parser.add_argument('--functions', nargs='+', choices=['asinh', 'acosh', 'atanh', 'erf', 'erfc', 'gamma', 'log_gamma'],
                        default=['asinh', 'acosh', 'atanh', 'erf', 'erfc', 'gamma', 'log_gamma'])
    parser.add_argument('--artifacts', type=Path, default=ROOT/'build/extended-math-mpfr')
    arguments = parser.parse_args()
    if not 1 <= arguments.samples <= 10000000:
        parser.error('--samples must be between 1 and 10000000')
    artifacts = arguments.artifacts
    artifacts.mkdir(parents=True, exist_ok=True)
    source = ['import math', 'import builtin']
    for name in ['asinh', 'acosh', 'atanh', 'erf', 'erfc', 'gamma', 'log_gamma']:
        for scalar in ['f64', 'f32', 'f16', 'bf16']:
            export = f'belgrade_{name}_{scalar}'
            expression = f'math.{name}(builtin.raw_float_from_bits<{scalar}>(bits))'
            if name == 'log_gamma':
                expression += '.log_abs'
            source += [f'@export("C", name: "{export}")',
                       f'func {export}(_ bits: UInt) -> UInt {{',
                       f'    return builtin.raw_float_bits({expression})', '}']
    for scalar in ['f64', 'f32', 'f16', 'bf16']:
        export = f'belgrade_log_gamma_sign_{scalar}'
        source += [f'@export("C", name: "{export}")',
                   f'func {export}(_ bits: UInt) -> UInt {{',
                   f'    return UInt(math.log_gamma(builtin.raw_float_from_bits<{scalar}>(bits)).sign + 1)', '}']
    exports = artifacts/'belgrade_exports.yugo'
    exports.write_text('\n'.join(source)+'\n')
    results = []

    def run(argv, timeout=300):
        argv = [str(value) for value in argv]
        result = subprocess.run(argv, cwd=ROOT, capture_output=True, text=True, timeout=timeout)
        results.append(dict(argv=argv, exit=result.returncode, stdout=result.stdout, stderr=result.stderr))
        (artifacts/'results.json').write_text(json.dumps(results, indent=2)+'\n')
        if result.stdout:
            print(result.stdout.strip(), flush=True)
        if result.returncode:
            raise RuntimeError(results[-1])

    for level in arguments.optimizations:
        optimization = '-'+level
        obj = artifacts/(optimization+'.o')
        binary = artifacts/('belgrade'+optimization)
        run([arguments.build/'yugoc', '-I', ROOT/'stdlib', optimization, '-c', exports, '-o', obj])
        run(['c++', '-std=c++20', '-O2', '-I'+str(arguments.mpfr_prefix/'include'),
             ROOT/'scripts/math/validate_extended.cpp', obj, arguments.build/'libyugo_runtime.a',
             '-L'+str(arguments.mpfr_prefix/'lib'), '-lmpfr', '-lgmp', '-o', binary])
        run([binary, arguments.samples, *arguments.functions])


if __name__ == '__main__':
    main()
