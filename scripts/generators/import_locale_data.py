#!/usr/bin/env python3
"""Vendor the selected CLDR 48 and Unicode 17 locale inputs from pinned archives."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[2]
PINNED = {'cldr-common-48.zip': '06c7c698d6fd8d67cefac15a0206b0109b00e0ef1636f86f84449fa959561f74',
          'UCD.zip': '2066d1909b2ea93916ce092da1c0ee4808ea3ef8407c94b4f14f5b7eb263d28e'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archives', type=Path, required=True)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    members = {
        'cldr-common-48.zip': [
            *[f'common/main/{name}.xml' for name in ['root', 'en', 'en_001', 'en_US', 'en_GB',
                                                   'en_GH', 'tr', 'sr', 'sr_Cyrl', 'sr_Latn', 'ak', 'ak_GH',
                                                   'bs', 'bs_Latn', 'bs_Cyrl', 'hr', 'sl', 'mk',
                                                   'sr_Cyrl_ME', 'sr_Latn_ME', 'sq', 'ro']],
            *[f'common/collation/{name}.xml' for name in ['root', 'tr', 'sr', 'sr_Latn', 'hr',
                                                        'bs', 'bs_Cyrl', 'sl', 'mk', 'sq', 'ro']],
            'common/supplemental/supplementalData.xml',
            *[f'common/uca/{name}' for name in ['allkeys_CLDR.txt', 'FractionalUCA.txt',
                'CollationTest_CLDR_NON_IGNORABLE.txt', 'CollationTest_CLDR_NON_IGNORABLE_SHORT.txt',
                'CollationTest_CLDR_SHIFTED.txt', 'CollationTest_CLDR_SHIFTED_SHORT.txt']]],
        'UCD.zip': ['SpecialCasing.txt', 'PropList.txt', 'Scripts.txt']}
    output = ROOT/'stdlib/locale/data'
    output.mkdir(parents=True, exist_ok=True)
    manifest = dict(cldr='48', unicode='17.0.0', archives=PINNED, files={})
    generated = {}
    for archive, names in members.items():
        path = args.archives/archive
        data = path.read_bytes()
        if hashlib.sha256(data).hexdigest() != PINNED[archive]:
            raise SystemExit(f'Pinned hash mismatch: {path}')
        with zipfile.ZipFile(path) as source:
            for member in names:
                content = source.read(member)
                name = member.replace('/', '_')+'.gz'
                compressed = gzip.compress(content, compresslevel=9, mtime=0)
                manifest['files'][name] = dict(archive=archive, member=member,
                    sha256=hashlib.sha256(content).hexdigest(), bytes=len(content))
                generated[output/name] = compressed
    generated[output/'locale-inputs.json'] = (json.dumps(manifest, indent=2)+'\n').encode()
    for path, content in generated.items():
        if args.check:
            if not path.exists() or path.read_bytes() != content:
                raise SystemExit(f'Vendored locale input differs: {path}')
        else:
            path.write_bytes(content)
    print(f'{len(manifest["files"])} pinned locale input members '+('verified' if args.check else 'imported'))


if __name__ == '__main__':
    main()
