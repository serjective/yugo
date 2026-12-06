#!/usr/bin/env python3
"""Cross-build acceptance. --runner-json is an argv prefix, never a shell command.
The runner must see the same source/build paths (e.g. a Lima home mount).
"""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
parser = argparse.ArgumentParser()
parser.add_argument('--compiler', type=Path, default=ROOT / 'build/release/yugoc')
parser.add_argument('--clang', default='/opt/homebrew/opt/llvm@22/bin/clang')
parser.add_argument('--linker', default='ld.lld')
parser.add_argument('--readelf', default='/opt/homebrew/opt/llvm@22/bin/llvm-readelf')
parser.add_argument('--architecture', choices=('arm64', 'x86_64'), default='arm64')
parser.add_argument('--runner-json', default='[]')
parser.add_argument('--examples', action='store_true', help='compare language examples with hosted execution')
args = parser.parse_args()
runner = json.loads(args.runner_json)
if not isinstance(runner, list) or not all(isinstance(item, str) for item in runner):
    parser.error('--runner-json must be an array of argument strings')
compiler = args.compiler.resolve()
target = f'--target={args.architecture}-linux'
clang_target = '--target=aarch64-unknown-linux-gnu' if args.architecture == 'arm64' else '--target=x86_64-unknown-linux-gnu'
architecture_flags = ['-mno-outline-atomics'] if args.architecture == 'arm64' else []

def run(command, code=0, output=None):
    result = subprocess.run([str(x) for x in command], capture_output=True, timeout=120)
    if len(result.stdout) + len(result.stderr) > 1048576:
        raise RuntimeError('subprocess output exceeded 1 MiB')
    if result.returncode != code or (output is not None and result.stdout != output):
        raise RuntimeError(f'{command!r}: exit {result.returncode}\n{result.stdout!r}\n{result.stderr!r}')
    return result

with tempfile.TemporaryDirectory(prefix='system-linux-', dir=ROOT / 'build') as tmp:
    tmp = Path(tmp)
    runtime = compiler.parent / f'runtime/{args.architecture}-linux/freestanding/libyugo_runtime.a'
    for optimization in ('-O0', '-O2'):
        yobj, cobj = tmp / f'izmit{optimization}.o', tmp / f'izmit-host{optimization}.o'
        binary = tmp / f'izmit{optimization}'
        run([compiler, target, optimization, '-c',
             ROOT / 'tests/fixtures/system_linux_host.yugo', '-o', yobj])
        sections = run([args.readelf, '-S', yobj]).stdout
        assert b'.init_array' in sections and b'.ctors' not in sections, sections
        run([args.clang, clang_target, '-ffreestanding', '-fno-builtin',
             '-fno-stack-protector', *architecture_flags, optimization,
             '-c', ROOT / 'tests/fixtures/system_linux_host.c', '-o', cobj])
        run([args.linker, '-static', '--no-dynamic-linker', '-e', '_start', '-u', '_start',
             cobj, yobj, runtime, '-o', binary])
        run(runner + [str(binary)], code=67, output=b'6\n')
    if args.architecture == 'arm64':
        for optimization in ('-O0', '-O2'):
            yobj, cobj = tmp / f'kars{optimization}.o', tmp / f'kars-env{optimization}.o'
            binary = tmp / f'kars{optimization}'
            run([compiler, '--target=arm64-none', optimization, '-c',
                 ROOT / 'tests/fixtures/environment_host.yugo', '-o', yobj])
            for line in run([args.readelf, '-s', yobj]).stdout.splitlines():
                if b' UND ' in line and not line.strip().startswith(b'0:'):
                    assert line.split()[-1] in (b'yugo_env_trap', b'memcpy', b'memmove', b'memset'), line
            run([args.clang, clang_target, '-ffreestanding', '-fno-builtin',
                 '-fno-stack-protector', *architecture_flags, optimization, '-I', ROOT / 'include',
                 '-c', ROOT / 'tests/fixtures/environment_host.c', '-o', cobj])
            run([args.linker, '-static', '--no-dynamic-linker', '-e', '_start', cobj, yobj, '-o', binary])
            run(runner + [str(binary)], code=0, output=b'')
            run(runner + [str(binary), 'bounds'], code=67,
                output=b'trap kind=5 operands=0 at environment_host.yugo:8:18 index out of bounds a=0 b=0\n')
            run(runner + [str(binary), 'assert'], code=67,
                output=b'trap kind=10 operands=1 at environment_host.yugo:15:5 a == 67 a=66 b=67\n')
            run(runner + [str(binary), 'panic'], code=67,
                output=b'trap kind=11 operands=6 at panic.yugo:5:5 kars stopped\n')
    for profile in ('debug', 'release'):
        for optimization in ('-O0', '-O2'):
            for borrow in ('on', 'off'):
                binary = tmp / f'ankara-{profile}-{optimization}-{borrow}'
                run([compiler, target, f'--profile={profile}', optimization,
                     f'--borrow-check={borrow}', '--linker', args.linker,
                     ROOT / 'tests/fixtures/system.yugo', '-o', binary])
                headers = run([args.readelf, '-l', '-d', '-s', binary]).stdout
                assert b'INTERP' not in headers and b'NEEDED' not in headers
                # Only the mandatory ELF null symbol may be undefined.
                for line in headers.splitlines():
                    if b' UND ' in line:
                        assert line.strip().startswith(b'0:'), line
                run(runner + [str(binary), 'merhaba'], code=67,
                    output=b'67\n0.1\nmapped\n')
    for optimization in ('-O0', '-O2'):
        binary = tmp / f'stdlib-files{optimization}'
        scratch = tmp / f'stdlib-files-data{optimization}'
        scratch.mkdir()
        run([compiler, target, optimization, '--linker', args.linker,
             ROOT / 'tests/fixtures/stdlib_files.yugo', '-o', binary])
        headers = run([args.readelf, '-l', '-d', '-s', binary]).stdout
        assert b'INTERP' not in headers and b'NEEDED' not in headers
        run(runner + [str(binary), str(scratch)], code=67, output=b'stdlib-files-ok\n')
        assert not list(scratch.iterdir()), 'temporary directory was not cleaned up'
    child_helper = tmp / 'stdlib-child'
    run(runner + ['c++', '-std=c++20', '-O2', str(ROOT / 'tests/fixtures/stdlib_child.cpp'),
                  '-o', str(child_helper)])
    for optimization in ('-O0', '-O2'):
        binary = tmp / f'stdlib-process{optimization}'
        run([compiler, target, optimization, '--linker', args.linker,
             ROOT / 'tests/fixtures/stdlib_process.yugo', '-o', binary])
        headers = run([args.readelf, '-l', '-d', '-s', binary]).stdout
        assert b'INTERP' not in headers and b'NEEDED' not in headers
        for line in headers.splitlines():
            if b' UND ' in line:
                assert line.strip().startswith(b'0:'), line
        run(runner + [str(binary), str(child_helper)], code=67, output=b'stdlib-process-ok\n')
    for optimization in ('-O0', '-O2'):
        binary = tmp / f'stdlib-network{optimization}'
        run([compiler, target, optimization, '--linker', args.linker,
             ROOT / 'tests/fixtures/stdlib_network.yugo', '-o', binary])
        headers = run([args.readelf, '-l', '-d', '-s', binary]).stdout
        assert b'INTERP' not in headers and b'NEEDED' not in headers
        for line in headers.splitlines():
            if b' UND ' in line:
                assert line.strip().startswith(b'0:'), line
        run(runner + [str(binary)], code=67, output=b'stdlib-network-ok\n')
    for optimization in ('-O0', '-O2'):
        obj, binary = tmp / 'edirne.o', tmp / f'edirne{optimization}'
        run([args.clang, clang_target, '-ffreestanding', '-fno-builtin',
             '-fno-stack-protector', *architecture_flags, optimization,
             '-I', ROOT / 'include', '-c', ROOT / 'tests/fixtures/system_linux.c', '-o', obj])
        run([args.linker, '-static', '--no-dynamic-linker', '-e', '_start', '-u', '_start',
             obj, runtime, '-o', binary])
        run(runner + [str(binary)], code=67, output=b'linux-runtime-ok\n')
        run(runner + [str(binary), 'error'], code=67)
        run(runner + [str(binary), 'allocation'], code=67)
        run(runner + [str(binary), 'clone'], code=67)
        trapped = run(runner + [str(binary), 'etrap'], code=101)
        assert b'OS entropy unavailable' in trapped.stderr
    for optimization in ('-O0', '-O2'):
        obj, binary = tmp / 'vardar.o', tmp / f'vardar{optimization}'
        run([args.clang, clang_target, '-ffreestanding', '-fno-builtin', '-fno-stack-protector',
             *architecture_flags, optimization, '-I', ROOT / 'include',
             '-c', ROOT / 'tests/fixtures/linux_allocator.c', '-o', obj])
        run([args.linker, '-static', '-e', '_start', '-u', '_start', '--wrap=_yugo_sys_map',
             '--wrap=_yugo_sys_unmap', obj, runtime, '-o', binary])
        run(runner + [str(binary)], code=67)
    for name in ('stdlib_pure_expansion', 'stdlib_locale', 'stdlib_platform'):
        for optimization in ('-O0', '-O2'):
            binary = tmp / f'{name}{optimization}'
            run([compiler, target, optimization, '--linker', args.linker,
                 ROOT / 'tests/fixtures' / f'{name}.yugo', '-o', binary])
            headers = run([args.readelf, '-l', '-d', '-s', binary]).stdout
            assert b'INTERP' not in headers and b'NEEDED' not in headers
            for line in headers.splitlines():
                if b' UND ' in line:
                    assert line.strip().startswith(b'0:'), line
            run(runner + [str(binary)], code=67, output=b'')
    if args.examples:
        examples = ('associated-types', 'async', 'channels', 'closures', 'collections',
                    'concurrency', 'dynamic-protocols', 'generics', 'globals', 'maps',
                    'formatting', 'generators', 'metaprogramming', 'numerical', 'parallel', 'parser', 'patterns',
                    'resources', 'views')
        for name in examples:
            source = ROOT / 'examples' / (name + '.yugo')
            hosted = tmp / ('host-' + name)
            run([compiler, '--link-libc=on', '-O2', source, '-o', hosted])
            reference = subprocess.run([str(hosted)], capture_output=True, timeout=30)
            for optimization in ('-O0', '-O2'):
                binary = tmp / ('linux-' + name + optimization)
                run([compiler, target, optimization, '--linker', args.linker,
                     source, '-o', binary])
                headers = run([args.readelf, '-l', '-d', '-s', binary]).stdout
                assert b'INTERP' not in headers and b'NEEDED' not in headers
                for line in headers.splitlines():
                    if b' UND ' in line:
                        assert line.strip().startswith(b'0:'), line
                actual = run(runner + [str(binary)], code=reference.returncode, output=reference.stdout)
                assert actual.stderr == reference.stderr
        print(f'Linux example parity: {len(examples)} programs at O0/O2 passed')
    environment_runs = 8 if args.architecture == 'arm64' else 0
    print(f'Linux {args.architecture} acceptance: 8 Yugo configurations, 2 C-hosted Yugo objects, '
          f'{environment_runs} no-runtime environment runs, 2 stdlib filesystem runs, 2 stdlib process runs, '
          '2 stdlib network runs, 6 pure/locale/platform runs and '
          '10 freestanding runtime/fault runs and 2 allocator runs passed')
