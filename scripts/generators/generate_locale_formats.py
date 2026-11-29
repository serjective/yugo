#!/usr/bin/env python3
"""Resolve selected CLDR 48 locale inheritance and emit compact formatting tables."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import xml.etree.ElementTree as ET

from table_assets import embedded_tables, write_outputs

ROOT = Path(__file__).resolve().parents[2]
LOCALES = ['root', 'en_US', 'en_GB', 'en_GH', 'tr', 'sr_Cyrl', 'sr_Latn', 'ak', 'ak_GH',
           'bs_Latn', 'bs_Cyrl', 'hr', 'sl', 'mk', 'sr_Cyrl_ME', 'sr_Latn_ME', 'sq', 'ro']
# Explicit equivalent spellings only; lookup does not perform general fallback.
ALIASES = {'sr': 'sr_Cyrl', 'sr-RS': 'sr_Cyrl', 'sr-Cyrl-RS': 'sr_Cyrl',
           'sr-Latn-RS': 'sr_Latn', 'bs': 'bs_Latn', 'bs-BA': 'bs_Latn',
           'bs-Latn-BA': 'bs_Latn', 'bs-Cyrl-BA': 'bs_Cyrl', 'hr-HR': 'hr',
           'sl-SI': 'sl', 'mk-MK': 'mk', 'sr-ME': 'sr_Latn_ME',
           'cnr': 'sr_Latn_ME', 'cnr-ME': 'sr_Latn_ME', 'sq-AL': 'sq', 'ro-RO': 'ro'}
DATA = ROOT/'stdlib/locale/data'


def component(tag, attributes=()):
    return (tag, tuple(sorted(attributes)))


def xpath(value, base=()):
    result = list(base)
    for part in value.split('/'):
        if part in ['', '.']:
            continue
        if part == '..':
            result.pop()
            continue
        tag = part.split('[', 1)[0]
        attributes = re.findall(r"\[@([\w-]+)=['\"]([^'\"]+)['\"]\]", part)
        result.append(component(tag, attributes))
    return tuple(result)


class Data:
    def __init__(self):
        self.manifest = json.loads((DATA/'locale-inputs.json').read_text())
        self.inputs = {}
        self.leaves, self.aliases = {}, {}
        for name in self.manifest['files']:
            if name.startswith('common_main_'):
                locale = name.removeprefix('common_main_').removesuffix('.xml.gz')
                root = self.read(name)
                leaves, aliases = {}, {}

                def walk(node, path):
                    attributes = [(key, value) for key, value in node.attrib.items()
                                  if key not in ['draft', 'references']]
                    path = (*path, component(node.tag, attributes))
                    if not len(node) and node.text:
                        leaves[path] = node.text
                    for child in node:
                        if child.tag == 'alias':
                            if child.get('source') != 'locale':
                                raise ValueError('Unexpected external locale alias')
                            aliases[path] = xpath(child.attrib['path'], path)
                        else:
                            walk(child, path)
                walk(root, ())
                self.leaves[locale], self.aliases[locale] = leaves, aliases
        self.supplemental = self.read('common_supplemental_supplementalData.xml.gz')
        self.parents = {}
        for group in self.supplemental.findall('parentLocales'):
            if group.get('component'):
                continue
            for node in group:
                for locale in node.get('locales', '').split():
                    self.parents[locale] = node.attrib['parent']

    def read(self, name):
        data = gzip.decompress((DATA/name).read_bytes())
        digest = hashlib.sha256(data).hexdigest()
        if digest != self.manifest['files'][name]['sha256']:
            raise ValueError(f'Pinned CLDR input differs: {name}')
        self.inputs[name] = digest
        return ET.fromstring(data)

    def chain(self, locale):
        result = []
        while locale not in result:
            if locale not in self.leaves:
                raise ValueError(f'Missing CLDR parent input: {locale}')
            result.append(locale)
            if locale == 'root':
                return result
            locale = self.parents.get(locale, locale.rsplit('_', 1)[0] if '_' in locale else 'root')
        raise ValueError('CLDR parent cycle')

    def resolve(self, locale, path, seen=()):
        key = (locale, path)
        if key in seen or len(seen) >= 32:
            raise ValueError(f'CLDR alias cycle: {key}')
        for parent in self.chain(locale):
            value = self.leaves.get(parent, {}).get(path)
            if value is not None:
                if value == '↑↑↑':
                    continue
                if value == '∅∅∅':
                    return None
                return value
            for size in range(len(path), 0, -1):
                target = self.aliases.get(parent, {}).get(path[:size])
                if target is not None:
                    return self.resolve(locale, (*target, *path[size:]), (*seen, key))
        return None

    def value(self, locale, path, fallback=None):
        result = self.resolve(locale, xpath('ldml/'+path))
        if result is None:
            if fallback is None:
                raise ValueError(f'Missing CLDR value: {locale} {path}')
            return fallback
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir', type=Path, default=ROOT/'stdlib/locale')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = Data()
    keys = {}
    numbers = "numbers/"
    for name in ['decimal', 'group', 'plusSign', 'minusSign', 'infinity', 'nan']:
        keys['number_'+re.sub(r'([A-Z])', r'_\1', name).lower()] = numbers+f"symbols[@numberSystem='latn']/{name}"
    keys['decimal_pattern'] = numbers+"decimalFormats[@numberSystem='latn']/decimalFormatLength/decimalFormat/pattern"
    currency_path = numbers+"currencyFormats[@numberSystem='latn']/currencyFormatLength/"
    keys['currency_pattern'] = currency_path+"currencyFormat[@type='standard']/pattern"
    keys['accounting_pattern'] = currency_path+"currencyFormat[@type='accounting']/pattern"
    calendar = "dates/calendars/calendar[@type='gregorian']/"
    for kind in ['date', 'time', 'dateTime']:
        for style in ['short', 'medium', 'long', 'full']:
            key = ('datetime' if kind == 'dateTime' else kind)+'_'+style
            keys[key] = calendar+f"{kind}Formats/{kind}FormatLength[@type='{style}']/{kind}Format/pattern"
    for context in ['format', 'stand-alone']:
        for width in ['abbreviated', 'wide', 'narrow']:
            for month in range(1, 13):
                name = f"month_{context.replace('-', '_')}_{width}_{month}"
                keys[name] = calendar+f"months/monthContext[@type='{context}']/monthWidth[@type='{width}']/month[@type='{month}']"
        for width in ['abbreviated', 'wide', 'narrow', 'short']:
            for day in ['mon', 'tue', 'wed', 'thu', 'fri', 'sat', 'sun']:
                name = f"day_{context.replace('-', '_')}_{width}_{day}"
                keys[name] = calendar+f"days/dayContext[@type='{context}']/dayWidth[@type='{width}']/day[@type='{day}']"
    for width in ['abbreviated', 'wide', 'narrow']:
        for period in ['am', 'pm']:
            keys[f'period_{width}_{period}'] = calendar+f"dayPeriods/dayPeriodContext[@type='format']/dayPeriodWidth[@type='{width}']/dayPeriod[@type='{period}']"
    for kind in ['eraNames', 'eraAbbr', 'eraNarrow']:
        keys[re.sub(r'([A-Z])', r'_\1', kind).lower()] = calendar+f"eras/{kind}/era[@type='1']"
    for name in ['hourFormat', 'gmtFormat', 'gmtZeroFormat']:
        keys[re.sub(r'([A-Z])', r'_\1', name).lower()] = 'dates/timeZoneNames/'+name
    currencies = set()
    for leaves in data.leaves.values():
        for path in leaves:
            for tag, attributes in path:
                if tag == 'currency':
                    name = dict(attributes).get('type')
                    if name and re.fullmatch('[A-Z]{3}', name):
                        currencies.add(name)
    currencies = sorted(currencies)
    currency_start = len(keys)
    for currency in currencies:
        keys['currency_'+currency.lower()] = numbers+f"currencies/currency[@type='{currency}']/symbol"
    resolved = {}
    grouping_digits = {}
    for locale in LOCALES:
        resolved[locale] = {name: data.value(locale, path, name[-3:].upper() if name.startswith('currency_') and name not in ['currency_pattern'] else None)
                            for name, path in keys.items()}
        if not re.fullmatch(r'\+HH([:.])mm; ?-HH\1mm', resolved[locale]['hour_format']):
            raise ValueError('Review localized GMT hours for changed CLDR input')
        for kind in ['date', 'time']:
            for style in ['short', 'medium', 'long', 'full']:
                pattern = re.sub(r"'(?:[^']|'')*'", '', resolved[locale][kind+'_'+style])
                if set(re.findall('[A-Za-z]', pattern)) - set('yMLdEahHmsGz'):
                    raise ValueError('Unsupported date/time pattern field')
        # The runtime implements these pinned patterns, not an open-ended LDML parser.
        for name in ['decimal_pattern', 'currency_pattern', 'accounting_pattern']:
            if not re.fullmatch(r'[¤\u00a0#0.,;()]+', resolved[locale][name]):
                raise ValueError(f'Unsupported numeric pattern: {locale} {name}')
        grouping_digits[locale] = int(data.value(locale, numbers+'minimumGroupingDigits'))
        if grouping_digits[locale] not in [1, 2]:
            raise ValueError('Review grouping policy for changed CLDR input')
        for side in ['beforeCurrency', 'afterCurrency']:
            path = numbers+f"currencyFormats[@numberSystem='latn']/currencySpacing/{side}/"
            expected = {'currencyMatch': '[[:^S:]&[:^Z:]]', 'surroundingMatch': '[:digit:]', 'insertBetween': '\u00a0'}
            for name, value in expected.items():
                if data.value(locale, path+name) != value:
                    raise ValueError('Review currency spacing for changed CLDR input')
        for name in ['currencyDecimal', 'currencyGroup']:
            regular = 'number_decimal' if name == 'currencyDecimal' else 'number_group'
            if data.value(locale, numbers+f"symbols[@numberSystem='latn']/{name}", resolved[locale][regular]) != resolved[locale][regular]:
                raise ValueError('Review currency-specific separators')
    unicode_dir = ROOT/'stdlib/unicode/data'
    unicode_manifest = json.loads((unicode_dir/'manifest.json').read_text())
    unicode_bytes = gzip.decompress((unicode_dir/'UnicodeData.txt.gz').read_bytes())
    digest = hashlib.sha256(unicode_bytes).hexdigest()
    if digest != unicode_manifest['files']['UnicodeData.txt.gz']['sha256']:
        raise ValueError('Pinned UnicodeData input differs')
    data.inputs['UnicodeData.txt.gz'] = digest
    categories = {int(fields[0], 16): fields[2] for fields in
                  (line.split(';') for line in unicode_bytes.decode().splitlines())}
    spacing = bytearray()
    for locale in LOCALES:
        for currency in currencies:
            symbol = resolved[locale]['currency_'+currency.lower()]
            before = categories.get(ord(symbol[0]), 'Cn')[0] not in 'SZ'
            after = categories.get(ord(symbol[-1]), 'Cn')[0] not in 'SZ'
            spacing.append(int(before) | (int(after) << 1))
    fractions = data.supplemental.find('currencyData/fractions')
    digits = {node.attrib['iso4217']: int(node.attrib['digits']) for node in fractions}
    default_digits = digits['DEFAULT']
    pool = bytearray()
    locations = {}
    index = bytearray()
    for locale in LOCALES:
        for key in keys:
            value = resolved[locale][key]
            if value not in locations:
                encoded = value.encode()
                if len(encoded) > 65535:
                    raise ValueError('CLDR string exceeds table record length')
                locations[value] = len(pool), len(encoded)
                pool += encoded
            start, length = locations[value]
            index += start.to_bytes(4, 'little') + length.to_bytes(2, 'little')
    tables = dict(cldr_text_pool=pool, cldr_text_index=index,
                  cldr_currency_codes=''.join(currencies).encode(),
                  cldr_currency_digits=bytes(digits.get(name, default_digits) for name in currencies),
                  cldr_currency_spacing=spacing,
                  cldr_minimum_grouping=bytes(grouping_digits[name] for name in LOCALES))
    lines = ['// Generated by scripts/generators/generate_locale_formats.py; CLDR 48. Do not edit.', 'import core',
             f'const cldr_key_count: Int = {len(keys)}', f'const cldr_currency_start: Int = {currency_start}']
    lines.append(f'const locale_count: Int = {len(LOCALES)}')
    for number, locale in enumerate(LOCALES):
        lines.append(f'const locale_{locale.lower()}: Int = {number}')
    names = ', '.join(json.dumps(name.replace('_', '-')) for name in LOCALES)
    lines += ['func locale_name(_ index: Int) -> StaticString {',
              f'    let names: [StaticString; {len(LOCALES)}] = [{names}]',
              '    return names[index]', '}']
    names = ', '.join(json.dumps(name) for name in ALIASES)
    identifiers = ', '.join(f'locale_{name.lower()}' for name in ALIASES.values())
    lines += [f'const locale_alias_count: Int = {len(ALIASES)}',
              'func locale_alias_name(_ index: Int) -> StaticString {',
              f'    let names: [StaticString; {len(ALIASES)}] = [{names}]',
              '    return names[index]', '}',
              'func locale_alias_id(_ index: Int) -> Int {',
              f'    let identifiers: [Int; {len(ALIASES)}] = [{identifiers}]',
              '    return identifiers[index]', '}']
    for number, name in enumerate(keys):
        if number < currency_start:
            lines.append(f'const cldr_{name}: Int = {number}')
    accessors, assets = embedded_tables(args.output_dir, tables)
    lines.extend(accessors)
    report = dict(cldr='48', locales=LOCALES, aliases=ALIASES,
                  parents={name: data.chain(name) for name in LOCALES},
                  inputs=data.inputs, key_paths=keys, resolved=resolved, minimum_grouping_digits=grouping_digits,
                  currency_digits={name: digits.get(name, default_digits) for name in currencies},
                  tables={name: dict(bytes=len(content), sha256=hashlib.sha256(content).hexdigest())
                          for name, content in tables.items()})
    generated = {args.output_dir/'format_tables.yugo': '\n'.join(lines)+'\n',
                 args.output_dir/'data/format-tables.json': json.dumps(report, ensure_ascii=False, indent=2)+'\n'}
    write_outputs({**generated, **assets}, check=args.check)
    print(f'CLDR formatting data: {len(LOCALES)} locales, {len(keys)} keys, {len(currencies)} currencies, {len(pool)} UTF8 bytes')


if __name__ == '__main__':
    main()
