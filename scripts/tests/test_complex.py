#!/usr/bin/env python3
"""Check complex multiplication/division against installed 512-bit MPFR at O0/O2."""
import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, default=ROOT/'build/release')
    parser.add_argument('--mpfr-prefix', type=Path, default=Path('/opt/homebrew'))
    arguments = parser.parse_args()
    artifacts = ROOT/'build/complex-mpfr'
    artifacts.mkdir(parents=True, exist_ok=True)
    source = ['import math', 'import builtin']
    for scalar in ['f64', 'f32', 'f16', 'bf16']:
        for operation, method in [('mul', 'multiplied'), ('div', 'divided')]:
            for component in ['real', 'imaginary']:
                export = f'belgrade_{operation}_{component}_{scalar}'
                source += [f'@export("C", name: "{export}")',
                           f'func {export}(_ a: UInt, _ b: UInt, _ c: UInt, _ d: UInt) -> UInt {{',
                           f'    let left = math.Complex<{scalar}>(real: builtin.raw_float_from_bits<{scalar}>(a), imaginary: builtin.raw_float_from_bits<{scalar}>(b))',
                           f'    let right = math.Complex<{scalar}>(real: builtin.raw_float_from_bits<{scalar}>(c), imaginary: builtin.raw_float_from_bits<{scalar}>(d))',
                           f'    return builtin.raw_float_bits(left.{method}(right).{component})', '}']
    exports = artifacts/'belgrade_exports.yugo'
    exports.write_text('\n'.join(source)+'\n')
    results = []

    def run(argv):
        argv = [str(value) for value in argv]
        result = subprocess.run(argv, cwd=ROOT, capture_output=True, text=True, timeout=300)
        results.append(dict(argv=argv, exit=result.returncode, stdout=result.stdout, stderr=result.stderr))
        (artifacts/'results.json').write_text(json.dumps(results, indent=2)+'\n')
        if result.stdout:
            print(result.stdout.strip(), flush=True)
        if result.returncode:
            raise RuntimeError(results[-1])

    for optimization in ['-O0', '-O2']:
        obj = artifacts/(optimization+'.o')
        binary = artifacts/('belgrade'+optimization)
        run([arguments.build/'yugoc', '-I', ROOT/'stdlib', optimization, '-c', exports, '-o', obj])
        run(['c++', '-std=c++20', '-O2', '-I'+str(arguments.mpfr_prefix/'include'),
             ROOT/'scripts/math/validate_complex.cpp', obj, arguments.build/'libyugo_runtime.a',
             '-L'+str(arguments.mpfr_prefix/'lib'), '-lmpfr', '-lgmp', '-o', binary])
        run([binary])


if __name__ == '__main__':
    main()
