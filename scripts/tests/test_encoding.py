#!/usr/bin/env python3
"""Compare streaming encoding with Python Unicode codecs and host iconv, offline."""
import argparse
import ctypes
import ctypes.util
import json
from pathlib import Path
import random
import platform
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
CODECS = ['utf-8', 'utf-16-le', 'utf-16-be', 'utf-32-le', 'utf-32-be', 'ascii',
          'iso8859_1', 'iso8859_2', 'iso8859_9', 'cp1250', 'cp1251', 'cp1252', 'cp1254']
I = ctypes.c_int64
U8 = ctypes.c_uint8
U32 = ctypes.c_uint32


def validate(path, exhaustive):
    library = ctypes.CDLL(str(path.resolve()))
    decode = library.belgrade_decode
    decode.argtypes = [I, I, ctypes.POINTER(U8), I, I, I, ctypes.POINTER(U32)]
    decode.restype = I
    encode = library.belgrade_encode
    encode.argtypes = [I, I, ctypes.POINTER(U32), I, I, ctypes.POINTER(U8)]
    encode.restype = I
    checks = 0

    def decoded(index, data, replace, chunk, capacity):
        nonlocal checks
        try:
            expected = [ord(value) for value in data.decode(CODECS[index], 'replace' if replace else 'strict')]
        except UnicodeDecodeError as error:
            expected = -error.start - 1
        source = (U8 * len(data)).from_buffer_copy(data)
        output = (U32 * (len(data) + 8))()
        actual = decode(index, replace, source, len(data), chunk, capacity, output)
        result = list(output[:actual]) if actual >= 0 else actual
        checks += 1
        if result != expected:
            raise AssertionError(dict(codec=CODECS[index], data=data.hex(), replacement=replace,
                                      chunk=chunk, capacity=capacity, actual=result, expected=expected))

    def encoded(index, scalars, replace, chunk):
        nonlocal checks
        text = ''.join(chr(value) for value in scalars)
        try:
            expected = text.encode(CODECS[index], 'replace' if replace else 'strict')
        except UnicodeEncodeError as error:
            expected = -error.start - 1
        source = (U32 * len(scalars))(*scalars)
        output = (U8 * (4 * len(scalars) + 8))()
        actual = encode(index, replace, source, len(scalars), chunk, output)
        result = bytes(output[:actual]) if actual >= 0 else actual
        checks += 1
        if result != expected:
            raise AssertionError(dict(codec=CODECS[index], scalars=scalars, replacement=replace,
                                      chunk=chunk, actual=result, expected=expected))
        return expected

    scalars = [value for value in range(0x110000 if exhaustive else 0x10000)
               if not 0xD800 <= value <= 0xDFFF]
    if not exhaustive:
        scalars += [0x10000, 0x1F600, 0x10FFFF]
    for index in range(5):
        for start in range(0, len(scalars), 256):
            batch = scalars[start:start + 256]
            data = encoded(index, batch, 0, 67)
            decoded(index, data, 0, 67, 4)
        print(f'{CODECS[index]}: {len(scalars)} scalar encodings/decodings matched', flush=True)

    for index in range(5, len(CODECS)):
        for byte in range(256):
            for replace in [0, 1]:
                decoded(index, bytes([67, byte, 67]), replace, 1, 1)
            try:
                scalar = ord(bytes([byte]).decode(CODECS[index]))
            except UnicodeDecodeError:
                continue
            encoded(index, [67, scalar, 67], 0, 1)
        for value in [0x20AC, 0x11E, 0x130, 0x131, 0x410, 0x401, 0x1F600]:
            for replace in [0, 1]:
                encoded(index, [67, value, 67], replace, 1)

    sarajevo = random.Random(67)
    boundaries = [bytes([value]) for value in range(256)]
    boundaries += [bytes.fromhex(value) for value in
                   ['e18043', 'eda080', 'e08080', 'f09043', 'f4908080', 'f0908080',
                    '00d84300', '00d867', 'd8000067', '0000d800', '00001100',
                    'efbbbf', 'fffe', 'feff', 'fffe0000', '0000feff']]
    boundaries += [sarajevo.randbytes(sarajevo.randrange(0, 17)) for _ in range(1024)]
    for index in range(5):
        for data in boundaries:
            for replace in [0, 1]:
                for chunk in [1, 2, 3, 4, max(1, len(data))]:
                    for capacity in [1, 4]:
                        decoded(index, data, replace, chunk, capacity)
    print(f'{checks} native codec comparisons passed', flush=True)

    # The generator also uses Python for legacy maps: independently compare every
    # assigned mapping with the platform iconv implementation where it is available.
    iconv_path = ctypes.util.find_library('iconv')
    iconv_checks = 0
    if iconv_path:
        iconv = ctypes.CDLL(iconv_path, use_errno=True)
        iconv.iconv_open.argtypes = [ctypes.c_char_p, ctypes.c_char_p]
        iconv.iconv_open.restype = ctypes.c_void_p
        iconv.iconv_close.argtypes = [ctypes.c_void_p]
        iconv.iconv.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p), ctypes.POINTER(ctypes.c_size_t),
                               ctypes.POINTER(ctypes.c_void_p), ctypes.POINTER(ctypes.c_size_t)]
        iconv.iconv.restype = ctypes.c_size_t
        for codec in CODECS[5:]:
            name = codec.replace('iso8859_', 'ISO-8859-')
            descriptor = iconv.iconv_open(b'UTF-32LE', name.encode())
            if descriptor == ctypes.c_void_p(-1).value:
                raise RuntimeError(f'iconv does not support {name}')
            try:
                for byte in range(256):
                    try:
                        expected = ord(bytes([byte]).decode(codec))
                    except UnicodeDecodeError:
                        continue
                    source = ctypes.create_string_buffer(bytes([byte]))
                    output = ctypes.create_string_buffer(4)
                    src = ctypes.c_void_p(ctypes.addressof(source))
                    dst = ctypes.c_void_p(ctypes.addressof(output))
                    src_left, dst_left = ctypes.c_size_t(1), ctypes.c_size_t(4)
                    result = iconv.iconv(descriptor, ctypes.byref(src), ctypes.byref(src_left),
                                         ctypes.byref(dst), ctypes.byref(dst_left))
                    if result == ctypes.c_size_t(-1).value or int.from_bytes(output.raw, 'little') != expected:
                        raise AssertionError(dict(codec=codec, byte=byte, expected=expected, iconv=output.raw.hex()))
                    iconv_checks += 1
            finally:
                iconv.iconv_close(descriptor)
        print(f'{iconv_checks} assigned legacy mappings matched host iconv', flush=True)
    else:
        print('Host iconv unavailable: independent legacy mapping comparison skipped', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, default=ROOT/'build/release')
    parser.add_argument('--exhaustive', action='store_true')
    parser.add_argument('--library', type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.library:
        validate(args.library, args.exhaustive)
        return
    artifacts = ROOT/'build/encoding-reference'
    artifacts.mkdir(parents=True, exist_ok=True)
    records = []
    for optimization in ['-O0', '-O2']:
        obj = artifacts/(optimization+'.o')
        library = artifacts/('belgrade'+optimization+('.dylib' if platform.system() == 'Darwin' else '.so'))
        commands = [[args.build/'yugoc', '-I', ROOT/'stdlib', optimization, '-c',
                     ROOT/'tests/fixtures/encoding_reference.yugo', '-o', obj],
                    ['c++', '-dynamiclib' if platform.system() == 'Darwin' else '-shared', obj, args.build/'libyugo_runtime.a', '-o', library],
                    [sys.executable, Path(__file__), '--library', library] +
                    (['--exhaustive'] if args.exhaustive else [])]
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
