#!/usr/bin/env python3
"""Validate Unicode 17 locale casing against an installed Unicode 17 ICU, offline."""
import argparse
import ctypes
import json
from pathlib import Path
import platform
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]


def validate(library_path, prefix):
    major = re.search(r'#define U_ICU_VERSION_MAJOR_NUM\s+(\d+)',
                      (prefix/'include/unicode/uvernum.h').read_text()).group(1)
    suffix = '.dylib' if platform.system() == 'Darwin' else '.so'
    icu = ctypes.CDLL(str(prefix/('lib/libicuuc'+suffix)))
    def function(name, arguments, result):
        value = getattr(icu, name+'_'+major)
        value.argtypes, value.restype = arguments, result
        return value
    integer = ctypes.c_int32
    pointer = ctypes.c_void_p
    version = function('u_getUnicodeVersion', [ctypes.POINTER(ctypes.c_uint8)], None)
    actual_version = (ctypes.c_uint8 * 4)()
    version(actual_version)
    if tuple(actual_version[:3]) != (17, 0, 0):
        raise RuntimeError(f'Unicode 17 ICU required, found {list(actual_version)}')
    opened = function('ucasemap_open', [ctypes.c_char_p, ctypes.c_uint32, ctypes.POINTER(integer)], pointer)
    closed = function('ucasemap_close', [pointer], None)
    transforms = [function('ucasemap_utf8'+name,
                  [pointer, pointer, integer, ctypes.c_char_p, integer, ctypes.POINTER(integer)], integer)
                  for name in ['ToLower', 'ToUpper', 'FoldCase']]
    library = ctypes.CDLL(str(library_path.resolve()))
    mapped = library.belgrade_case
    mapped.argtypes = [ctypes.c_int64, ctypes.c_int64, ctypes.c_char_p, ctypes.c_int64,
                       pointer, ctypes.c_int64]
    mapped.restype = ctypes.c_int64
    count = 0
    inputs = []
    for start in range(0, 0x110000, 256):
        inputs.append(''.join(chr(value) for value in range(start, min(start + 256, 0x110000))
                              if not 0xD800 <= value <= 0xDFFF).encode())
    contexts = ['Iİiı', 'I\u0307 I\u0323\u0307 I\u0301\u0307',
                'İ ΟΣ ΟΣΑ ΟΣ\'A ΟΣ\u0301', 'AΣ\u0301A', 'ΣA Σ AΣ', 'AΣ\u0345A',
                'Straße ﬃ ђљњ ɛɔ', 'AΣ'+'\u0301'*1000, 'AΣ'+'\u0301'*1000+'A',
                'I'+'\u0323'*1000+'\u0307']
    inputs += [value.encode() for value in contexts]
    for turkish in [0, 1]:
        error = integer(0)
        handle = opened(b'tr' if turkish else b'root', turkish, ctypes.byref(error))
        if not handle or error.value > 0:
            raise RuntimeError(f'ICU case-map creation failed: {error.value}')
        try:
            for operation, transform in enumerate(transforms):
                for source in inputs:
                    capacity = max(16, len(source) * 4 + 16)
                    expected = ctypes.create_string_buffer(capacity)
                    actual = ctypes.create_string_buffer(capacity)
                    error = integer(0)
                    length = transform(handle, expected, capacity, source, len(source), ctypes.byref(error))
                    if error.value > 0:
                        raise RuntimeError(f'ICU transform failed: {error.value}')
                    actual_length = mapped(turkish, operation, source, len(source), actual, capacity)
                    if actual_length != length or actual.raw[:actual_length] != expected.raw[:length]:
                        raise AssertionError(dict(turkish=turkish, operation=operation,
                            input=source.hex(), actual=actual.raw[:max(0,actual_length)].hex(),
                            expected=expected.raw[:length].hex(), actual_length=actual_length))
                    count += 1
        finally:
            closed(handle)
    print(f'{count} casing comparisons passed against ICU {major}/Unicode 17; every scalar in root/tr lower/upper/fold')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, default=ROOT/'build/release')
    parser.add_argument('--module-path', type=Path, default=ROOT/'stdlib')
    parser.add_argument('--icu-prefix', type=Path, default=Path('/opt/homebrew/opt/icu4c'))
    parser.add_argument('--library', type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.library:
        validate(args.library, args.icu_prefix)
        return
    artifacts = ROOT/'build/locale-case-reference'
    artifacts.mkdir(parents=True, exist_ok=True)
    records = []
    for optimization in ['-O0', '-O2']:
        obj = artifacts/(optimization+'.o')
        library = artifacts/('belgrade'+optimization+('.dylib' if platform.system() == 'Darwin' else '.so'))
        commands = [[args.build/'yugoc', '-I', args.module_path, '-I', ROOT/'stdlib', optimization, '-c',
                     ROOT/'tests/fixtures/locale_case_reference.yugo', '-o', obj],
                    ['c++', '-dynamiclib' if platform.system() == 'Darwin' else '-shared',
                     obj, args.build/'libyugo_runtime.a', '-o', library],
                    [sys.executable, Path(__file__), '--library', library, '--icu-prefix', args.icu_prefix]]
        for command in commands:
            command = [str(value) for value in command]
            result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=300)
            records.append(dict(argv=command, exit=result.returncode, stdout=result.stdout, stderr=result.stderr))
            (artifacts/'results.json').write_text(json.dumps(records, indent=2)+'\n')
            if result.stdout:
                print(result.stdout.strip(), flush=True)
            if result.returncode:
                raise RuntimeError(records[-1])


if __name__ == '__main__':
    main()
