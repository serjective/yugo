#!/usr/bin/env python3
"""Independent exact-float references: exhaustive 16-bit inputs, seeded binary32/64.

No dependency downloads. Native O0/O2, including subnormal and special values.
Constant/interpreter/vector behavior is covered by stdlib/core/tests/float_parts.yugo.
"""
import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, default=ROOT/'build/release')
    arguments = parser.parse_args()
    artifacts = ROOT/'build/float-parts-reference'
    artifacts.mkdir(parents=True, exist_ok=True)
    source = ['import core', 'import builtin']
    operations = {'next': ('_ first: UInt, _ second: UInt', 'core.next_after(value, other)'),
                  'scale': ('_ first: UInt, _ second: Int', 'core.ldexp(value, second)'),
                  'fraction': ('_ first: UInt', 'core.frexp(value).fraction'),
                  'exponent': ('_ first: UInt', 'core.frexp(value).exponent'),
                  'modulo': ('_ first: UInt, _ second: UInt', 'core.fmod(value, other)'),
                  'remainder': ('_ first: UInt, _ second: UInt', 'core.remainder(value, other)')}
    for scalar in ['f64', 'f32', 'f16', 'bf16']:
        for name, (parameters, expression) in operations.items():
            export = f'belgrade_{name}_{scalar}'
            result = 'Int' if name == 'exponent' else 'UInt'
            source += [f'@export("C", name: "{export}")',
                       f'func {export}({parameters}) -> {result} {{',
                       f'    let value = builtin.raw_float_from_bits<{scalar}>(first)']
            if name in ['next', 'modulo', 'remainder']:
                source += [f'    let other = builtin.raw_float_from_bits<{scalar}>(second)']
            value = expression if name == 'exponent' else f'builtin.raw_float_bits({expression})'
            source += [f'    return {value}', '}']
    exports = artifacts/'belgrade_exports.yugo'
    exports.write_text('\n'.join(source)+'\n')
    results = []

    def run(argv, timeout=180):
        argv = [str(value) for value in argv]
        result = subprocess.run(argv, cwd=ROOT, capture_output=True, text=True, timeout=timeout)
        results.append(dict(argv=argv, exit=result.returncode, stdout=result.stdout, stderr=result.stderr))
        (artifacts/'results.json').write_text(json.dumps(results, indent=2)+'\n')
        if result.returncode:
            raise RuntimeError(results[-1])
        if result.stdout:
            print(result.stdout.strip(), flush=True)

    for optimization in ['-O0', '-O2']:
        obj = artifacts/(optimization+'.o')
        binary = artifacts/('belgrade'+optimization)
        run([arguments.build/'yugoc', '-I', ROOT/'stdlib', optimization, '-c', exports, '-o', obj])
        run(['c++', '-std=c++20', '-O2', ROOT/'tests/fixtures/float_parts_reference.cpp', obj,
             arguments.build/'libyugo_runtime.a', '-o', binary])
        run([binary])


if __name__ == '__main__':
    main()
