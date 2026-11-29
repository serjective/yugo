#!/usr/bin/env python3
"""Systems stdlib acceptance on native Linux or a runner sharing the checkout paths.

Both hosted and freestanding artifacts execute at O0/O2. Hosted cross targets are
emitted as objects and linked by the runner's C++ driver. The hosted runtime must
have been built for that target from the same source. No shell commands are used.
"""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
parser = argparse.ArgumentParser()
parser.add_argument('--compiler', type=Path, default=ROOT / 'build/release/yugoc')
parser.add_argument('--architecture', choices=('arm64', 'x86_64'), required=True)
parser.add_argument('--runner-json', default='[]')
parser.add_argument('--hosted-runtime', type=Path, required=True)
parser.add_argument('--cc', default='c++')
parser.add_argument('--linker', default='ld.lld')
parser.add_argument('--runner-scratch-root', help='guest writable root when the shared checkout is read-only')
args = parser.parse_args()
runner = json.loads(args.runner_json)
if not isinstance(runner, list) or not all(isinstance(x, str) for x in runner):
    parser.error('--runner-json must be an argument array')
compiler = str(args.compiler.resolve())

def run(command, expected=0):
    command = [str(x) for x in command]
    result = subprocess.run(command, capture_output=True, timeout=120)
    print(json.dumps(dict(command=command, expected=expected, actual=result.returncode)), flush=True)
    if result.returncode != expected:
        raise RuntimeError(f'{result.stdout.decode(errors="replace")}\n{result.stderr.decode(errors="replace")}')
    return result

with tempfile.TemporaryDirectory(prefix='systems-stdlib-', dir=ROOT / 'build') as directory:
    directory = Path(directory)
    guest = directory
    if args.runner_scratch_root:
        result = run(runner + ['mktemp', '-d', args.runner_scratch_root + '/yugo-systems-stdlib.XXXXXXXX'])
        guest = Path(result.stdout.decode().strip())
    helper = guest / 'child'
    run(runner + [args.cc, '-O2', ROOT / 'tests/fixtures/stdlib_child.cpp', '-o', helper])
    for hosted in (False, True):
        for optimization in ('-O0', '-O2'):
            for fixture in ('stdlib_system_memory', 'stdlib_entries', 'stdlib_wait_set',
                            'stdlib_jit', 'stdlib_capture', 'stdlib_process', 'stdlib_files',
                            'stdlib_vectors', 'stdlib_controls', 'stdlib_ipc', 'stdlib_codecs'):
                name = f'{fixture}-{hosted}-{optimization}'
                binary = (guest if hosted else directory) / name
                command = [compiler, '--target=' + args.architecture + '-linux',
                           '--link-libc=' + ('on' if hosted else 'off'), optimization,
                           ROOT / f'tests/fixtures/{fixture}.yugo']
                if hosted:
                    obj = (directory / name).with_suffix('.o')
                    run(command + ['-c', '-o', obj])
                    run(runner + [args.cc, obj, args.hosted_runtime, '-pthread', '-ldl', '-lm', '-o', binary])
                else:
                    run(command + ['--linker', args.linker, '-o', binary])
                program_args = []
                if fixture in ('stdlib_capture', 'stdlib_process'):
                    program_args = [helper]
                scratch = guest / (binary.name + '-data')
                if fixture in ('stdlib_entries', 'stdlib_files', 'stdlib_vectors', 'stdlib_controls', 'stdlib_ipc'):
                    run(runner + ['mkdir', str(scratch)])
                    program_args = [scratch]
                if fixture in ('stdlib_controls', 'stdlib_ipc'):
                    program_args.append(helper)
                run(runner + [binary, *program_args], 67)
                if fixture in ('stdlib_entries', 'stdlib_files', 'stdlib_vectors', 'stdlib_controls', 'stdlib_ipc'):
                    run(runner + ['python3', '-c', 'import pathlib,sys; assert not list(pathlib.Path(sys.argv[1]).iterdir()), "temporary directory not cleaned"', scratch])
    if guest != directory:
        run(runner + ['python3', '-c', 'import shutil,sys; shutil.rmtree(sys.argv[1])', guest])
print('systems stdlib O0/O2 hosted/freestanding execution passed')
