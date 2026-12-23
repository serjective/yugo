#!/usr/bin/env python3
"""Owned C/Yugo ABI oracle at O0/O2. A Linux runner is an argv prefix, never a shell."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--compiler', type=Path, default=ROOT / 'build/release/yugoc')
parser.add_argument('--target', choices=('arm64-macos', 'x86_64-macos', 'arm64-linux'), required=True)
parser.add_argument('--linker', default='ld.lld')
parser.add_argument('--runner-json', default='[]')
parser.add_argument('--build-only', action='store_true')
args = parser.parse_args()
runner = json.loads(args.runner_json)
if not isinstance(runner, list) or not all(isinstance(x, str) for x in runner):
    parser.error('--runner-json must be an array of strings')


def run(command):
    result = subprocess.run([str(x) for x in command], capture_output=True, timeout=120)
    if result.returncode:
        raise RuntimeError(f'{command!r}: exit {result.returncode}\n{result.stdout!r}\n{result.stderr!r}')


with tempfile.TemporaryDirectory(prefix='c-ffi-', dir=ROOT / 'build') as directory:
    root = Path(directory)
    fixture = ROOT / 'tests/fixtures/c-ffi'
    (root / 'src').mkdir()
    for name in ('ankara.h', 'ankara.c'):
        shutil.copyfile(fixture / name, root / name)
    shutil.copyfile(fixture / 'main.yugo', root / 'src/main.yugo')
    (root / 'yugo.toml').write_text('''[package]
name = "ankara"
version = "0.1.0"
[ffi.balkan]
headers = ["ankara.h"]
allow = ["ANKARA_VALUE", "Belgrade*", "Sarajevo*", "Izmir*", "Ankara*", "Skopje*",
         "Ohrid*", "Nis*", "Edirne*", "ankara_*", "belgrade_*", "sarajevo_*", "izmir_*", "skopje_*", "ohrid_*"]
sources = ["ankara.c"]
''')
    for profile, optimization in (('debug', '-O0'), ('release', '-O2')):
        command = [args.compiler.resolve(), 'build', '--manifest-path', root / 'yugo.toml',
                   '--target=' + args.target, '--profile=' + profile, optimization, '--linker', args.linker]
        run(command)
        if not args.build_only:
            run(runner + [str(root / 'build' / profile / 'ankara')])
    print(f'C FFI {args.target}: O0/O2 ' + ('cross-builds passed' if args.build_only else 'execution passed'))
