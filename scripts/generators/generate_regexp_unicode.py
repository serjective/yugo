#!/usr/bin/env python3
"""Offline Unicode 17 regexp data, using the shared checksum-verified UCD inputs."""
import argparse
import json
import struct
from collections import defaultdict
from pathlib import Path

from generate_unicode import inputs, interval, records
from table_assets import embedded_tables, write_outputs

ROOT = Path(__file__).resolve().parents[2]


def normalize(name):
    return ''.join(c.lower() for c in name if c not in '_- ')


def generate():
    source = inputs()
    categories = bytearray(0x110000)
    category_names = sorted({f[2] for f in records(source['UnicodeData.txt'])} | {'Cn'})
    category_id = {name: i for i, name in enumerate(category_names)}
    categories[:] = bytes([category_id['Cn']]) * len(categories)
    first = None
    for fields in records(source['UnicodeData.txt']):
        cp = int(fields[0], 16)
        if fields[1].endswith(', First>'):
            first = cp
        elif fields[1].endswith(', Last>'):
            categories[first:cp + 1] = bytes([category_id[fields[2]]]) * (cp + 1 - first)
            first = None
        else:
            categories[cp] = category_id[fields[2]]
    # Build sets once in the generator; runtime data is compact, sorted intervals.
    sets = {name: set() for name in category_names}
    for cp, ident in enumerate(categories):
        if not 0xD800 <= cp <= 0xDFFF:
            sets[category_names[ident]].add(cp)
    for category in 'CLMNPSZ':
        sets[category] = set().union(*(v for k, v in sets.items() if len(k) == 2 and k[0] == category))
    sets['LC'] = sets['Lu'] | sets['Ll'] | sets['Lt']
    binary = ['Alphabetic', 'White_Space', 'Join_Control', 'Default_Ignorable_Code_Point']
    for name in binary:
        sets[name] = set()
    for file in ['DerivedCoreProperties.txt', 'PropList.txt']:
        for fields in records(source[file]):
            if fields[1] in binary:
                sets[fields[1]].update(interval(fields[0]))
    aliases = {}
    script_aliases = {}
    for fields in records(source['PropertyValueAliases.txt']):
        if fields[0] == 'gc':
            for alias in fields[1:]:
                aliases[normalize(alias)] = fields[1]
                aliases['generalcategory=' + normalize(alias)] = fields[1]
                aliases['gc=' + normalize(alias)] = fields[1]
        elif fields[0] == 'sc':
            for alias in fields[1:]:
                script_aliases[alias] = fields[2]
    for fields in records(source['PropertyAliases.txt']):
        if len(fields) > 1 and fields[1] in binary:
            for alias in fields:
                aliases[normalize(alias)] = fields[1]
    scripts = defaultdict(set)
    scripts['Unknown'] = set(range(0x110000)) - set(range(0xD800, 0xE000))
    for fields in records(source['Scripts.txt']):
        points = set(interval(fields[0]))
        scripts[fields[1]].update(points)
        scripts['Unknown'].difference_update(points)
    extensions = {name: set(points) for name, points in scripts.items()}
    overrides = set()
    entries = []
    for fields in records(source['ScriptExtensions.txt']):
        points = set(interval(fields[0]))
        overrides.update(points)
        entries.append((points, fields[1].split()))
    for points in extensions.values():
        points.difference_update(overrides)
    for points, names in entries:
        for name in names:
            extensions.setdefault(script_aliases[name], set()).update(points)
    for alias, name in script_aliases.items():
        if name not in scripts:
            scripts[name] = set()
            extensions.setdefault(name, set())
        for prefix in ('sc=', 'script='):
            aliases[prefix + normalize(alias)] = 'sc=' + name
        for prefix in ('scx=', 'scriptextensions='):
            aliases[prefix + normalize(alias)] = 'scx=' + name
    sets.update({'sc=' + k: v for k, v in scripts.items()})
    sets.update({'scx=' + k: v for k, v in extensions.items()})
    sets['word'] = sets['Alphabetic'] | sets['M'] | sets['Nd'] | sets['Pc'] | sets['Join_Control']
    names = ['word', 'Nd', 'White_Space'] + sorted(set(sets) - {'word', 'Nd', 'White_Space'})
    ids = {name: i for i, name in enumerate(names)}
    ranges = bytearray()
    directory = bytearray()
    for name in names:
        start = len(ranges) // 8
        last = low = -2
        for cp in sorted(sets[name]):
            if cp != last + 1:
                if low >= 0:
                    ranges.extend(struct.pack('<II', low, last))
                low = cp
            last = cp
        if low >= 0:
            ranges.extend(struct.pack('<II', low, last))
        directory.extend(struct.pack('<II', start, len(ranges) // 8 - start))
    folded = defaultdict(set)
    for fields in records(source['CaseFolding.txt']):
        if fields[1] in ('C', 'S'):
            a, b = int(fields[0], 16), int(fields[2], 16)
            folded[b].update((a, b))
    cycles = {}
    for points in folded.values():
        ordered = sorted(points)
        for i, cp in enumerate(ordered):
            if cp in cycles:
                raise ValueError('simple-fold equivalence classes must be disjoint')
            cycles[cp] = ordered[(i + 1) % len(ordered)]
    fold = b''.join(struct.pack('<II', a, b) for a, b in sorted(cycles.items()))
    alias_text = bytearray()
    alias_index = bytearray()
    for alias, name in sorted(aliases.items()):
        encoded = alias.encode('ascii')
        alias_index.extend(struct.pack('<III', len(alias_text), len(encoded), ids[name]))
        alias_text.extend(encoded)
    blobs = {'regexp_directory': directory, 'regexp_ranges': ranges,
             'regexp_fold': fold, 'regexp_alias_index': alias_index, 'regexp_alias_text': alias_text}
    output = '// Generated by scripts/generators/generate_regexp_unicode.py; Unicode 17.0.0.\n'
    module = ROOT / 'stdlib/unicode'
    accessors, assets = embedded_tables(module, blobs)
    outputs = {module / 'regexp_tables.yugo': output + '\n'.join(accessors) + '\n', **assets}
    return outputs, {name: len(blob) for name, blob in blobs.items()}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    arguments = parser.parse_args()
    outputs, sizes = generate()
    write_outputs(outputs, check=arguments.check)
    print(json.dumps({'unicode': '17.0.0', 'bytes': sizes, 'total': sum(sizes.values())}))
