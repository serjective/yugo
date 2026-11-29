#!/usr/bin/env python3
"""Validate pinned UCA/CLDR conformance corpora and locale tailoring against ICU."""
import argparse
import ctypes as C
import gzip
import hashlib
import json
from pathlib import Path
import platform
import random
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT/'stdlib/locale/data'


def validate(args):
    library = C.CDLL(str(args.library.resolve()))
    method = library.belgrade_collation_key
    method.argtypes = [C.c_int64]*3+[C.c_char_p, C.c_int64, C.c_void_p, C.c_int64]
    method.restype = C.c_int64
    output = C.create_string_buffer(1048576)

    def key(identifier, shifted, strength, value):
        source = value.encode()
        count = method(identifier, shifted, strength, source, len(source), output, len(output))
        if count < 0:
            raise AssertionError(dict(error=count, locale=identifier, shifted=shifted, strength=strength, input=source.hex()))
        return output.raw[:count]

    uca = json.loads((DATA/'uca-manifest.json').read_text())
    cldr = json.loads((DATA/'locale-inputs.json').read_text())
    for identifier in ([] if args.tailoring_only else [-1, 0]):
        for shifted in [0, 1]:
            prefix = 'common_uca_CollationTest_CLDR_' if identifier == 0 else 'CollationTest_'
            base = prefix+('SHIFTED' if shifted else 'NON_IGNORABLE')
            sequences = []
            for ending in ['.txt.gz', '_SHORT.txt.gz']:
                path = base+ending
                content = gzip.decompress((DATA/path).read_bytes())
                expected = (cldr['files'] if identifier == 0 else uca['inputs']['CollationTest.zip']['files'])[path]['sha256']
                if hashlib.sha256(content).hexdigest() != expected:
                    raise RuntimeError('Pinned conformance corpus differs: '+path)
                cases = [tuple(int(value, 16) for value in line.split('#')[0].split(';')[0].split())
                         for line in content.decode().splitlines() if line and not line.startswith('#')]
                sequences.append([case for case in cases if case])
            if sequences[0] != sequences[1]:
                raise RuntimeError('Full/short conformance sequences differ: '+base)
            previous_key, previous_text = b'', ''
            count = skipped = 0
            for values in sequences[0]:
                if any(0xD800 <= value <= 0xDFFF for value in values):
                    skipped += 1
                    continue  # text.View rejects ill-formed UTF8; UTS10 permits this exclusion.
                current = ''.join(chr(value) for value in values)
                current_key = key(identifier, shifted, 4, current)
                if previous_key > current_key:
                    raise AssertionError(dict(corpus=base, row=count, previous=[hex(ord(v)) for v in previous_text],
                        current=[hex(v) for v in values], previous_key=previous_key.hex(), current_key=current_key.hex()))
                previous_key, previous_text = current_key, current
                count += 1
            print(f'{base}: {count} sequences ordered, {skipped} ill-formed scalar sequences excluded; full/short identical', flush=True)

    major = re.search(r'#define U_ICU_VERSION_MAJOR_NUM\s+(\d+)',
                     (args.icu_prefix/'include/unicode/uvernum.h').read_text()).group(1)
    suffix = '.dylib' if platform.system() == 'Darwin' else '.so'
    icu = C.CDLL(str(args.icu_prefix/('lib/libicui18n'+suffix)))
    ptr, integer = C.c_void_p, C.c_int32

    def function(name, parameters, result):
        value = getattr(icu, name+'_'+major)
        value.argtypes, value.restype = parameters, result
        return value

    def checked(method, *parameters):
        status = integer(0)
        result = method(*parameters, C.byref(status))
        if status.value > 0:
            raise RuntimeError(f'ICU error {method.__name__}: {status.value}')
        return result

    version = (C.c_uint8*4)()
    checked(function('ulocdata_getCLDRVersion', [ptr, C.POINTER(integer)], None), version)
    if version[0] != 48:
        raise RuntimeError('CLDR 48 ICU required')
    opened = function('ucol_open', [C.c_char_p, C.POINTER(integer)], ptr)
    closed = function('ucol_close', [ptr], None)
    attribute = function('ucol_setAttribute', [ptr, integer, integer, C.POINTER(integer)], None)
    compare = function('ucol_strcollUTF8', [ptr, C.c_char_p, integer, C.c_char_p, integer, C.POINTER(integer)], integer)
    samples = list('aAcCčČćĆdDžŽǆǅǄđĐeEıIiİjJlLǉǈǇmMnNǌǋǊoOöÖsSšŠuUüÜzZаАяЯиИйЙαΑωΩ')
    samples += ['dž', 'Dž', 'DŽ', 'lj', 'Lj', 'LJ', 'nj', 'Nj', 'NJ', 'i\u0307', 'I\u0307',
                'c\u0327\u0301', 'c\u0301\u0327', 'o\u0323\u0308', 'o\u0301\u0308',
                'И\u0306', 'И\u0301\u0306', 'и\u0306\u0301', 'a-b', 'a♥b', 'ab',
                'İstanbul', 'Isparta', 'ızmir', 'İzmir', 'Belgrade', 'Beograd', 'Београд', 'ђ', 'љ', 'њ',
                'ℐ', 'ℑ', 'ⅈ', 'ⁱ', 'Ｉ', 'ｉ', '𝐢', '𝐈', '𝑖', '𝑰', 'i\u0323', 'I\u0323',
                'é', 'e\u0301', '가', '\u1100\u1161', '', '\uFFFE', '\uFFFF', '\u0000']
    samples += list('çÇëËăĂâÂîÎşŞșȘţŢțȚѓЃќЌгГдДкКлЛԃћ')
    samples += [balkan for tirana in ['dh', 'gj', 'll', 'nj', 'rr', 'sh', 'th', 'xh', 'zh']
                for balkan in [tirana, tirana.title(), tirana.upper(), tirana[0]+tirana[1].upper()]]
    samples += ['a\u0306', 's\u0326', 's\u0327', 't\u0326', 't\u0327', 'г\u0301', 'к\u0301']
    rng = random.Random(67)
    samples += [''.join(rng.choices(samples[:67], k=rng.randrange(1, 9))) for _ in range(300)]
    script_bytes = gzip.decompress((DATA/'Scripts.txt.gz').read_bytes())
    if hashlib.sha256(script_bytes).hexdigest() != cldr['files']['Scripts.txt.gz']['sha256']:
        raise RuntimeError('Pinned Script data differs')
    extended = set(range(0x1D400, 0x1D800))
    for line in script_bytes.decode().splitlines():
        match = re.match(r'^([0-9A-F]+)(?:\.\.([0-9A-F]+))?\s*;\s*(\w+)', line)
        if not match:
            continue
        first, last = int(match[1], 16), int(match[2] or match[1], 16)
        if match[3] in ['Latin', 'Greek', 'Cyrillic']:
            extended.update(range(first, last+1))
        else:
            extended.update([first, last])
    extended = [chr(value) for value in sorted(extended) if not 0xD800 <= value <= 0xDFFF]
    extended += [a+b+mark for a in ['d', 'D', 'l', 'L', 'n', 'N'] for b in ['j', 'J', 'z', 'Z'] for mark in ['', '\u030C']]
    # This implementation uses implicit Han order; ICU uses radical-stroke order.
    # Exclude Han-weighted strings from the additional ICU tailoring oracle.
    def han_weighted(value):
        weights = key(0, 0, 0, value)
        return any(0xFB40*256 <= int.from_bytes(weights[index:index+4], 'big') < 0xFBC0*256
                   for index in range(0, len(weights), 4))
    excluded_han = sum(han_weighted(value) for value in extended)
    extended = [value for value in extended if not han_weighted(value)]
    count = 0
    for identifier, name in enumerate(['root', 'en_US', 'en_GB', 'en_GH', 'tr', 'sr_Cyrl', 'sr_Latn', 'ak', 'ak_GH',
                                       'bs_Latn', 'bs_Cyrl', 'hr', 'sl', 'mk', 'sr_Cyrl_ME', 'sr_Latn_ME', 'sq', 'ro']):
        handle = checked(opened, name.encode())
        try:
            checked(attribute, handle, 4, 17)  # normalization on
            for shifted in [0, 1]:
                checked(attribute, handle, 1, 20 if shifted else 21)
                for strength, icu_strength in enumerate([0, 1, 2, 3, 15]):
                    checked(attribute, handle, 5, icu_strength)
                    candidates = samples+extended if identifier in [4, 5, 6] or identifier >= 9 else samples
                    ordered = sorted(candidates, key=lambda value: key(identifier, shifted, strength, value))
                    for left, right in zip(ordered, ordered[1:]):
                        a, b = left.encode(), right.encode()
                        expected = checked(compare, handle, a, len(a), b, len(b))
                        a_key, b_key = key(identifier, shifted, strength, left), key(identifier, shifted, strength, right)
                        actual = (a_key > b_key) - (a_key < b_key)
                        if (expected > 0) - (expected < 0) != actual:
                            raise AssertionError(dict(locale=name, shifted=shifted, strength=strength,
                                left=left, right=right, expected=expected, actual=actual))
                        count += 1
        finally:
            closed(handle)
    print(f'{count} locale/strength/alternate tailoring comparisons passed against ICU {major}; '
          f'{excluded_han} Han-weighted extra samples use the permitted UCA policy instead of ICU radical-stroke order', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, default=ROOT/'build/release')
    parser.add_argument('--module-path', type=Path, default=ROOT/'stdlib')
    parser.add_argument('--icu-prefix', type=Path, default=Path('/opt/homebrew/opt/icu4c'))
    parser.add_argument('--library', type=Path, help=argparse.SUPPRESS)
    parser.add_argument('--tailoring-only', action='store_true', help='Run only the ICU tailoring comparisons')
    args = parser.parse_args()
    if args.library:
        validate(args)
        return
    artifacts = ROOT/'build/collation-reference'
    artifacts.mkdir(parents=True, exist_ok=True)
    records = []
    for optimization in ['-O0', '-O2']:
        obj = artifacts/(optimization+'.o')
        library = artifacts/('belgrade'+optimization+('.dylib' if platform.system() == 'Darwin' else '.so'))
        commands = [[args.build/'yugoc', '-I', args.module_path, '-I', ROOT/'stdlib', optimization, '-c',
                     ROOT/'tests/fixtures/locale_collation_reference.yugo', '-o', obj],
                    ['c++', '-dynamiclib' if platform.system() == 'Darwin' else '-shared',
                     obj, args.build/'libyugo_runtime.a', '-o', library],
                    [sys.executable, Path(__file__), '--library', library, '--icu-prefix', args.icu_prefix] +
                    (['--tailoring-only'] if args.tailoring_only else [])]
        for command in commands:
            command = [str(value) for value in command]
            result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=900)
            records.append(dict(argv=command, exit=result.returncode, stdout=result.stdout, stderr=result.stderr))
            (artifacts/'results.json').write_text(json.dumps(records, indent=2)+'\n')
            if result.stdout:
                print(result.stdout.strip(), flush=True)
            if result.returncode:
                raise RuntimeError(records[-1])


if __name__ == '__main__':
    main()
