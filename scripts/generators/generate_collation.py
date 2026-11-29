#!/usr/bin/env python3
"""Generate bounded UCA 17 / CLDR 48 collation tables from pinned source data."""
import argparse
from collections import defaultdict
import gzip
import hashlib
import json
from pathlib import Path
import re
import xml.etree.ElementTree as ET

from table_assets import embedded_tables, write_outputs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT/'stdlib/locale/data'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir', type=Path, default=ROOT/'stdlib/locale')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    inputs = {}

    def read(name, directory=DATA, manifest='locale-inputs.json'):
        metadata = json.loads((directory/manifest).read_text())
        content = gzip.decompress((directory/name).read_bytes())
        digest = hashlib.sha256(content).hexdigest()
        expected = (metadata['inputs']['allkeys.txt']['sha256'] if manifest == 'uca-manifest.json'
                    else metadata['files'][name]['sha256'])
        if digest != expected:
            raise ValueError(f'Pinned input differs: {name}')
        inputs[name] = digest
        return content.decode()

    unicode_data = read('UnicodeData.txt.gz', ROOT/'stdlib/unicode/data', 'manifest.json')
    assigned, decompositions, combining = set(), {}, {}
    range_start = None
    for line in unicode_data.splitlines():
        fields = line.split(';')
        scalar = int(fields[0], 16)
        if fields[1].endswith(', First>'):
            range_start = scalar
        elif fields[1].endswith(', Last>'):
            assigned.update(range(range_start, scalar+1))
            range_start = None
        else:
            assigned.add(scalar)
        combining[scalar] = int(fields[3])
        if fields[5] and not fields[5].startswith('<'):
            decompositions[scalar] = tuple(int(value, 16) for value in fields[5].split())

    def nfd(value):
        def decompose(scalar):
            return sum((decompose(part) for part in decompositions[scalar]), ()) if scalar in decompositions else (scalar,)
        scalars = list(sum((decompose(ord(char)) for char in value), ()))
        for index in range(1, len(scalars)):
            current = index
            while current and combining.get(scalars[current], 0) and combining.get(scalars[current-1], 0) > combining.get(scalars[current], 0):
                scalars[current-1], scalars[current] = scalars[current], scalars[current-1]
                current -= 1
        return tuple(scalars)

    def allkeys(content):
        mappings, implicit, variables = {}, [], set()
        for line in content.splitlines():
            line = line.split('#')[0].strip()
            if not line:
                continue
            if line.startswith('@implicitweights'):
                first, last, base = re.fullmatch(r'@implicitweights ([0-9A-F]+)\.\.([0-9A-F]+); ([0-9A-F]+)', line).groups()
                implicit.append((int(first, 16), int(last, 16), int(base, 16)))
                continue
            if line.startswith('@'):
                if line != '@version 17.0.0':
                    raise ValueError(f'Unsupported UCA directive {line}')
                continue
            keys, raw = line.split(';')
            key = tuple(int(value, 16) for value in keys.split())
            ces = []
            for marker, primary, secondary, tertiary in re.findall(r'\[([.*])([0-9A-F]+)\.([0-9A-F]+)\.([0-9A-F]+)\]', raw):
                primary, secondary, tertiary = int(primary, 16), int(secondary, 16), int(tertiary, 16)
                if marker == '*':
                    variables.add(primary)
                ces.append((primary*256, secondary, tertiary*256))
            if not ces or len(key) > 3 or len(ces) > 127 or key in mappings:
                raise ValueError(f'Unsupported collation entry: {line}')
            mappings[key] = tuple(ces)
        minimum, maximum = min(variables), max(variables)
        for ces in mappings.values():
            for primary, _, _ in ces:
                primary //= 256
                if minimum <= primary <= maximum and primary not in variables:
                    raise ValueError('Variable weights no longer form an interval')
        return mappings, implicit, (minimum*256, maximum*256)

    ducet, implicit, ducet_variable = allkeys(read('allkeys.txt.gz', manifest='uca-manifest.json'))
    cldr, _, cldr_variable = allkeys(read('common_uca_allkeys_CLDR.txt.gz'))
    if ducet.keys() - cldr.keys():
        raise ValueError('CLDR removed root keys; review override encoding')
    overrides = {key: value for key, value in cldr.items() if ducet.get(key) != value}

    def rules(name):
        root = ET.fromstring(read('common_collation_'+name+'.xml.gz'))
        node = root.find("collations/collation[@type='standard']/cr")
        return node.text.strip() if node is not None else ''

    def tailor(source, settings):
        result = {}
        source = ' '.join(source.split())
        for setting in settings:
            if setting not in source:
                raise ValueError(f'Missing expected setting {setting}')
            source = source.replace(setting, '')
        for rule in source.split('&'):
            rule = rule.strip()
            if not rule:
                continue
            before = rule.startswith('[before 1]')
            if before:
                rule = rule.removeprefix('[before 1]').strip()
            parts = re.split(r'(<+|=)', rule)
            reset = nfd(parts[0].strip())
            base = result.get(reset, cldr.get(reset))
            if base is None or len(base) != 1:
                raise ValueError(f'Unsupported reset: {parts[0]}')
            primary, secondary, tertiary = base[0]
            if before:
                primary -= 128
            for relation, text in zip(parts[1::2], parts[2::2]):
                key = nfd(text.strip())
                if not key or len(key) > 3:
                    raise ValueError(f'Unsupported tailoring target: {text}')
                if relation == '<':
                    primary += 1
                    secondary, tertiary = 0x20, 2*256
                elif relation == '<<<':
                    tertiary += 1
                elif relation == '=':
                    pass
                else:
                    raise ValueError(f'Unsupported relation: {relation}')
                result[key] = ((primary, secondary, tertiary),)
        return result

    turkish = tailor(rules('tr'), [])
    serbian_rules = rules('sr')
    if ' '.join(serbian_rules.split()) != '[reorder Cyrl] [suppressContractions [Ии]]':
        raise ValueError('Serbian Cyrillic tailoring changed')
    latin_rules = rules('sr_Latn')
    if latin_rules != '[import hr]':
        raise ValueError('Serbian Latin import changed')
    latin = tailor(rules('hr'), ['[reorder Latn Cyrl]'])
    if ' '.join(rules('bs').split()) != '[import hr]':
        raise ValueError('Bosnian Latin import changed')
    if ' '.join(rules('bs_Cyrl').split()) != '[import sr]':
        raise ValueError('Bosnian Cyrillic import changed')
    slovenian = tailor(rules('sl'), [])
    macedonian = tailor(rules('mk'), ['[reorder Cyrl]', '[suppressContractions [Ии]]'])
    albanian = tailor(rules('sq'), [])
    romanian = tailor(rules('ro'), [])
    fractional = read('common_uca_FractionalUCA.txt.gz')
    primary_groups = defaultdict(set)
    for line in fractional.splitlines():
        if not re.match(r'^[0-9A-F]', line) or '#' not in line:
            continue
        body, comment = line.split('#', 1)
        fractions = re.findall(r'\[([0-9A-F ]*),[^]]*\]', body)
        primaries = re.findall(r'\[([0-9A-F]{4})\.[0-9A-F]{4}\.[0-9A-F]{4}\]', comment)
        if len(fractions) != len(primaries):
            continue
        for fraction, primary in zip(fractions, primaries):
            if fraction.strip() and int(primary, 16):
                primary_groups[int(primary, 16)].add(int(fraction.split()[0], 16))
    group_ranges = {}
    for group in ['Latn', 'Grek', 'Cyrl']:
        tops = set(int(match[1], 16) for line in fractional.splitlines()
                   if (match := re.match(r'\[top_byte\s+([0-9A-F]{2})\s+([^]]+)\]', line))
                   and group in match[2].split())
        weights = [key for key, values in primary_groups.items() if values & tops]
        first, last = min(weights), max(weights)
        if any(values - tops for key, values in primary_groups.items() if first <= key <= last):
            raise ValueError(f'Noncontiguous script group {group}')
        group_ranges[group] = (first*256, (last+1)*256)

    ranges = []
    unified = set()
    for line in read('PropList.txt.gz').splitlines():
        match = re.match(r'^([0-9A-F]+)(?:\.\.([0-9A-F]+))?\s*;\s*Unified_Ideograph\b', line)
        if match:
            unified.update(range(int(match[1], 16), int(match[2] or match[1], 16)+1))
    classes = {}
    for scalar in unified:
        classes[scalar] = (0xFB40 if 0x4E00 <= scalar <= 0x9FFF or 0xF900 <= scalar <= 0xFAFF else 0xFB80, 0)
    for first, last, base in implicit:
        origin = min(start for start, _, candidate in implicit if candidate == base)
        for scalar in range(first, last+1):
            if scalar in assigned:
                classes[scalar] = (base, origin)
    for scalar, value in sorted(classes.items()):
        if ranges and ranges[-1][1]+1 == scalar and ranges[-1][2:] == value:
            ranges[-1] = (ranges[-1][0], scalar, *value)
        else:
            ranges.append((scalar, scalar, *value))

    tables, pool, pool_offsets = {}, bytearray(), {}
    word = lambda value: value.to_bytes(4, 'little')
    for name, mappings in [('ducet', ducet), ('cldr', overrides), ('tr', turkish), ('sr_latn', latin),
                           ('sl', slovenian), ('mk', macedonian), ('sq', albanian), ('ro', romanian)]:
        prefixes = {key[:count] for key in mappings for count in range(1, len(key))}
        complete = dict(mappings)
        for key in prefixes:
            complete.setdefault(key, ())
        for length in range(1, 4):
            encoded = bytearray()
            for key, ces in sorted(complete.items()):
                if len(key) != length:
                    continue
                if ces not in pool_offsets:
                    pool_offsets[ces] = len(pool)//12
                    pool += b''.join(word(weight) for ce in ces for weight in ce)
                encoded += b''.join(word(scalar) for scalar in key)
                encoded += word(pool_offsets[ces]) + bytes([len(ces) | (128 if key in prefixes else 0)])
            tables[f'collation_{name}_{length}'] = encoded
    tables['collation_elements'] = pool
    tables['collation_implicit_ranges'] = b''.join(word(value) for row in ranges for value in row)
    lines = ['// Generated by scripts/generators/generate_collation.py; UCA 17 / CLDR 48. Do not edit.',
             '// Primary and tertiary weights have eight fractional bits for tailoring.', 'import core']
    for name, bounds in [('ducet_variable', ducet_variable), ('cldr_variable', cldr_variable), *group_ranges.items()]:
        lines += [f'const collation_{name.lower()}_start: Int = {bounds[0]}',
                  f'const collation_{name.lower()}_end: Int = {bounds[1]}']
    accessors, assets = embedded_tables(args.output_dir, tables)
    lines.extend(accessors)
    report = dict(unicode='17.0.0', cldr='48', inputs=inputs, implicit_ranges=ranges,
                  reordering=group_ranges,
                  rules={name: rules(name) for name in ['tr', 'sr', 'sr_Latn', 'hr', 'bs', 'bs_Cyrl', 'sl', 'mk', 'sq', 'ro']},
                  mappings=dict(ducet=len(ducet), cldr_overrides=len(overrides), tr=len(turkish), sr_Latn=len(latin),
                                sl=len(slovenian), mk=len(macedonian), sq=len(albanian), ro=len(romanian)),
                  tables={name: dict(bytes=len(content), sha256=hashlib.sha256(content).hexdigest()) for name, content in tables.items()})
    generated = {args.output_dir/'collation_tables.yugo': '\n'.join(lines)+'\n',
                 args.output_dir/'data/collation-tables.json': json.dumps(report, ensure_ascii=False, indent=2)+'\n'}
    write_outputs({**generated, **assets}, check=args.check)
    print(f'Collation tables: {sum(len(value) for value in tables.values())} bytes; {report["mappings"]}')


if __name__ == '__main__':
    main()
