#!/usr/bin/env python3
"""Compare pinned CLDR 48 formatting with ICU 78, using exact binary decimal input."""
import argparse
import ctypes as C
from datetime import datetime, timedelta
from decimal import Decimal
import json
import math
from pathlib import Path
import platform
import random
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
CURRENCIES = ['USD', 'GBP', 'EUR', 'GHS', 'TRY', 'RSD', 'JPY', 'BHD', 'CLF', 'CHF', 'XTS', 'XXX', 'CAD', 'AFN',
              'BAM', 'MKD', 'ALL', 'RON']


def validate(args):
    major = re.search(r'#define U_ICU_VERSION_MAJOR_NUM\s+(\d+)',
                     (args.icu_prefix/'include/unicode/uvernum.h').read_text()).group(1)
    suffix = '.dylib' if platform.system() == 'Darwin' else '.so'
    icu = C.CDLL(str(args.icu_prefix/('lib/libicui18n'+suffix)))
    ptr, i32, i64, real = C.c_void_p, C.c_int32, C.c_int64, C.c_double
    status_ptr = C.POINTER(i32)

    def function(name, parameters, result):
        method = getattr(icu, name+'_'+major)
        method.argtypes, method.restype = parameters, result
        return method

    def checked(method, *parameters):
        status = i32(0)
        result = method(*parameters, C.byref(status))
        if status.value > 0:
            raise RuntimeError(f'{method.__name__}: ICU error {status.value}')
        return result

    version = (C.c_uint8 * 4)()
    checked(function('ulocdata_getCLDRVersion', [ptr, status_ptr], None), version)
    if version[0] != 48:
        raise RuntimeError(f'CLDR 48 ICU required: found {list(version)}')
    opened = function('unum_open', [i32, ptr, i32, C.c_char_p, ptr, status_ptr], ptr)
    closed = function('unum_close', [ptr], None)
    attribute = function('unum_setAttribute', [ptr, i32, i32], None)
    text_attribute = function('unum_setTextAttribute', [ptr, i32, ptr, i32, status_ptr], None)
    set_symbol = function('unum_setSymbol', [ptr, i32, ptr, i32, status_ptr], None)
    currency_digits = function('ucurr_getDefaultFractionDigits', [ptr, status_ptr], i32)
    formatted = function('unum_formatDecimal', [ptr, C.c_char_p, i32, ptr, i32, ptr, status_ptr], i32)
    library = C.CDLL(str(args.library.resolve()))
    number = library.belgrade_number
    number.argtypes = [i64, i64, real, i64, i64, i64, i64, ptr, i64]
    number.restype = i64
    date = library.belgrade_date
    date.argtypes = [i64] * 10 + [ptr, i64]
    date.restype = i64
    metadata = json.loads((args.module_path/'locale/data/format-tables.json').read_text())
    expected, actual = C.create_string_buffer(8192), C.create_string_buffer(8192)
    comparisons = 0
    fraction_overrides = {}
    symbol_overrides = {}
    values = [0.0, -0.0, 67.0, -67.125, 1.25, 1.75, 2.675, 999.9995, 1234567.125,
              999.0, 1000.0, 1234.5, -9999.0, 9999.9995, 10000.0,
              1e-300, 1e100, sys.float_info.max, float('inf'), -float('inf'), float('nan')]
    rng = random.Random(67)
    values += [rng.uniform(-1e12, 1e12) for _ in range(67)]
    for identifier, locale in enumerate(metadata['locales']):
        for kind in range(3):
            handle = checked(opened, [1, 2, 12][kind], None, 0, locale.encode(), None)
            try:
                # Legacy unum defaults to one grouping digit; request CLDR's strategy.
                attribute(handle, 22, -2)
                # ICU formatDecimal preserves exact binary-to-decimal input, whereas
                # formatDouble intentionally uses a shortest decimal approximation.
                for currency in range(len(CURRENCIES)) if kind else [-1]:
                    if kind:
                        code = CURRENCIES[currency].encode('utf-16-le')
                        checked(text_attribute, handle, 5, code, 3)
                        # ICU 78's Montenegro fallback uses Latin KM for this symbol;
                        # pinned CLDR main inheritance is sr_Cyrl_ME -> sr_Cyrl -> sr.
                        if locale == 'sr_Cyrl_ME' and CURRENCIES[currency] == 'BAM':
                            symbol = metadata['resolved'][locale]['currency_bam']
                            encoded = symbol.encode('utf-16-le')
                            checked(set_symbol, handle, 8, encoded, len(encoded)//2)
                            symbol_overrides[locale+'/BAM'] = dict(icu='KM', pinned=symbol)
                        installed_digits = checked(currency_digits, code+b'\0\0')
                        digits = metadata['currency_digits'][CURRENCIES[currency]]
                        if digits != installed_digits:
                            fraction_overrides[CURRENCIES[currency]] = dict(icu=installed_digits, pinned=digits)
                        attribute(handle, 6, digits)
                        attribute(handle, 7, digits)
                    for minimum, maximum in [(0, 0), (0, 3), (2, 6), (0, 17)] if not kind else [(0, 0)]:
                        if not kind:
                            attribute(handle, 6, maximum)
                            attribute(handle, 7, minimum)
                        for grouping in [0, 1]:
                            attribute(handle, 1, grouping)
                            for value in values:
                                source = str(Decimal.from_float(value)).encode()
                                length = checked(formatted, handle, source, len(source), expected, 4096, None)
                                wanted = expected.raw[:length*2].decode('utf-16-le').encode()
                                count = number(identifier, kind, value, minimum, maximum, grouping,
                                               max(0, currency), actual, 8192)
                                if count < 0 or actual.raw[:count] != wanted:
                                    raise AssertionError(dict(locale=locale, kind=kind, value=repr(value),
                                        currency=currency, minimum=minimum, maximum=maximum, grouping=grouping,
                                        expected=wanted.decode(), actual=actual.raw[:max(0, count)].decode(), count=count))
                                comparisons += 1
            finally:
                closed(handle)
    print(f'{comparisons} number/currency comparisons passed against ICU {major}, CLDR {list(version)}, '
          f'with pinned fraction settings; installed data differences: {fraction_overrides}; '
          f'symbol differences: {symbol_overrides}', flush=True)
    date_open = function('udat_open', [i32, i32, C.c_char_p, ptr, i32, ptr, i32, status_ptr], ptr)
    date_close = function('udat_close', [ptr], None)
    date_format = function('udat_format', [ptr, real, ptr, i32, ptr, status_ptr], i32)
    calendar = function('udat_getCalendar', [ptr], ptr)
    clone = function('ucal_clone', [ptr, status_ptr], ptr)
    change = function('ucal_setGregorianChange', [ptr, real, status_ptr], None)
    set_calendar = function('udat_setCalendar', [ptr, ptr], None)
    close_calendar = function('ucal_close', [ptr], None)
    dates = [datetime(year, month, 1, hour, 5, 9) for year in [1, 67, 1582, 1900, 2000, 2026, 9999]
             for month in range(1, 13) for hour in [0, 12, 23]]
    dates += [datetime(2024, 2, 29, 14, 59, 59), datetime(2026, 10, 16, 14, 5, 9)]
    date_comparisons = 0
    for identifier, locale in enumerate(metadata['locales']):
        row = metadata['resolved'][locale]
        for kind in range(3):
            for style, name in enumerate(['short', 'medium', 'long', 'full']):
                pattern = row[['date_', 'time_', 'datetime_'][kind]+name]
                if kind == 2:
                    pattern = pattern.replace('{1}', row['date_'+name]).replace('{0}', row['time_'+name])
                # This API receives offsets, not zone IDs. Request ICU's localized
                # GMT form explicitly rather than its specific-zone-name lookup.
                pattern = pattern.replace('zzzz', 'OOOO').replace('z', 'O')
                for offset in [0, 10800, -19800, 67]:
                    magnitude = abs(offset)
                    zone = ('GMT'+('-' if offset < 0 else '+')+
                            f'{magnitude//3600:02}:{magnitude//60%60:02}:{magnitude%60:02}').encode('utf-16-le')
                    # ICU 78 renders even zero O/OOOO with a numeric +0/+00:00.
                    # Our explicit-offset contract uses the pinned gmtZeroFormat.
                    # Supply that literal to the reference formatter as input.
                    configured = pattern
                    if offset == 0:
                        zero = "'"+row['gmt_zero_format'].replace("'", "''")+"'"
                        configured = configured.replace('OOOO', zero).replace('O', zero)
                    encoded = configured.encode('utf-16-le')
                    handle = checked(date_open, -2, -2, locale.encode(), zone, len(zone)//2, encoded, len(encoded)//2)
                    cal = checked(clone, calendar(handle))
                    checked(change, cal, -sys.float_info.max)
                    set_calendar(handle, cal)
                    close_calendar(cal)
                    try:
                        for value in dates:
                            milliseconds = ((value-datetime(1970, 1, 1)).total_seconds()-offset)*1000
                            length = checked(date_format, handle, milliseconds, expected, 4096, None)
                            wanted = expected.raw[:length*2].decode('utf-16-le').encode()
                            count = date(identifier, kind, style, value.year, value.month, value.day,
                                         value.hour, value.minute, value.second, offset, actual, 8192)
                            if count < 0 or actual.raw[:count] != wanted:
                                raise AssertionError(dict(locale=locale, kind=kind, pattern=pattern, value=str(value),
                                    offset=offset, expected=wanted.decode(), actual=actual.raw[:max(0, count)].decode(), count=count))
                            date_comparisons += 1
                    finally:
                        date_close(handle)
    print(f'{date_comparisons} Gregorian date/time comparisons passed against ICU {major} '
          'with pinned patterns and gmtZeroFormat', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, default=ROOT/'build/release')
    parser.add_argument('--module-path', type=Path, default=ROOT/'stdlib')
    parser.add_argument('--icu-prefix', type=Path, default=Path('/opt/homebrew/opt/icu4c'))
    parser.add_argument('--library', type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.library:
        validate(args)
        return
    artifacts = ROOT/'build/locale-format-reference'
    artifacts.mkdir(parents=True, exist_ok=True)
    records = []
    for optimization in ['-O0', '-O2']:
        obj = artifacts/(optimization+'.o')
        library = artifacts/('belgrade'+optimization+('.dylib' if platform.system() == 'Darwin' else '.so'))
        commands = [[args.build/'yugoc', '-I', args.module_path, '-I', ROOT/'stdlib', optimization, '-c',
                     ROOT/'tests/fixtures/locale_format_reference.yugo', '-o', obj],
                    ['c++', '-dynamiclib' if platform.system() == 'Darwin' else '-shared',
                     obj, args.build/'libyugo_runtime.a', '-o', library],
                    [sys.executable, Path(__file__), '--library', library, '--icu-prefix', args.icu_prefix,
                     '--module-path', args.module_path]]
        for command in commands:
            command = [str(value) for value in command]
            result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=600)
            records.append(dict(argv=command, exit=result.returncode, stdout=result.stdout, stderr=result.stderr))
            (artifacts/'results.json').write_text(json.dumps(records, indent=2)+'\n')
            if result.stdout:
                print(result.stdout.strip(), flush=True)
            if result.returncode:
                raise RuntimeError(records[-1])


if __name__ == '__main__':
    main()
