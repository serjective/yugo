#!/usr/bin/env python3
"""Generate packed conformance fixtures from the checksum-verified Unicode inputs."""
import argparse
import struct
from pathlib import Path
from generate_unicode import ROOT, inputs, records


def text(values):
    raw = ''.join(chr(int(x, 16)) for x in values.split()).encode('utf-8')
    return struct.pack('<H', len(raw)) + raw


def generate():
    source = inputs()
    normalization = bytearray()
    for line in source['NormalizationTest.txt'].splitlines():
        if line.startswith('@'):
            continue
        fields = line.split('#', 1)[0].strip().split(';')
        if len(fields) >= 5:
            for column in fields[:5]:
                normalization.extend(text(column))
    graphemes = bytearray()
    for line in source['auxiliary/GraphemeBreakTest.txt'].splitlines():
        sequence = line.split('#', 1)[0].split()
        if not sequence:
            continue
        content = bytearray()
        boundaries = []
        for item in sequence:
            if item == '÷':
                boundaries.append(len(content))
            elif item != '×':
                content.extend(chr(int(item, 16)).encode('utf-8'))
        graphemes.extend(struct.pack('<H', len(content)) + content)
        graphemes.extend(struct.pack('<H', len(boundaries) - 1))
        for boundary in boundaries[1:]:
            graphemes.extend(struct.pack('<H', boundary))
    folding = bytearray()
    for row in records(source['CaseFolding.txt']):
        if row[1] in ('C', 'F'):
            folding.extend(text(row[0]) + text(row[2]))
    result = '// Generated Unicode 17.0.0 conformance fixtures. See stdlib/unicode/data/LICENSE.txt.\n'
    for name, blob in [('normalization_corpus', normalization), ('grapheme_corpus', graphemes), ('folding_corpus', folding)]:
        encoded = ''.join(f'\\x{x:02X}' for x in blob)
        result += f'func {name}() -> StaticBytes {{ return b"{encoded}" }}\n'
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    output = ROOT / 'tests/unicode/corpus.yugo'
    data = generate()
    if args.check:
        if output.read_text() != data:
            raise SystemExit('Unicode conformance fixtures are stale')
    else:
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(data)
    print(f'{len(data)} source bytes')
