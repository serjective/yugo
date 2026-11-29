#!/usr/bin/env python3
"""Compare Yugo's TZif/calendar results with Python zoneinfo using identical files.

Offline: --zoneinfo can point at a pinned zic output tree. No claim that the host's
installed database is the bundled version. Artifacts and exact results stay in build/.
"""
import argparse
from datetime import datetime, timedelta, timezone
import io
import json
from pathlib import Path
import random
import struct
import subprocess
from zoneinfo import ZoneInfo

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_ZONES = ["Europe/Belgrade", "Europe/Istanbul", "America/New_York",
                 "Australia/Sydney", "Asia/Gaza", "Africa/Casablanca", "Pacific/Apia",
                 "Europe/Dublin", "Asia/Kathmandu", "Pacific/Chatham", "Antarctica/Troll",
                 "America/Santiago", "America/Nuuk", "Asia/Jerusalem", "Asia/Tehran",
                 "Europe/London", "Etc/UTC"]
PROGRAM = r'''
import core
import time
func ankara_failure(_ zone: Int, _ sample: Int, _ cause: time.Error) -> Int {
    print(zone); print(sample); print(cause); return 3
}
func ankara_word(_ bytes: ReadSpan<u8>, _ start: Int, _ width: Int) -> Int {
    var result = Int(bytes[start])
    if width == 8 && result >= 128 { result -= 256 }
    for index in (start + 1)..<(start + width) { result = result * 256 + Int(bytes[index]) }
    return result
}
func main() -> Int {
    let source = belgrade_vectors()
    let bytes = core.static_bytes(source)
    var cursor = 0
    var zone_index = 0
    while cursor < bytes.count {
        let count = ankara_word(bytes, cursor, 4)
        cursor += 4
        let zone = switch time.time_zone_tzif(bytes[cursor..<(cursor + count)], allocator: core.allocator()) {
            case .ok(let value): consume value
            case .err(let cause): return ankara_failure(zone_index, -1, cause)
        }
        cursor += count
        let samples = ankara_word(bytes, cursor, 4)
        cursor += 4
        for sample in 0..<samples {
            let instant = time.timestamp(seconds: ankara_word(bytes, cursor, 8), nanoseconds: 67)
            let stamp = switch instant { case .ok(let value): value; case .err(_): return 2 }
            let expected_offset = ankara_word(bytes, cursor + 8, 4) - 100000
            // RFC9636 marks -00 as unspecified. Python exposes its numeric
            // placeholder; Yugo deliberately reports the missing information.
            if bytes[cursor + 12] == 2 {
                switch zone.info(stamp) {
                    case .err(let cause): assert(cause.kind == .unknown_offset)
                    case .ok(_): return 9
                }
                cursor += 20
                continue
            }
            let info = switch zone.info(stamp) {
                case .ok(let value): value
                case .err(let cause): return ankara_failure(zone_index, sample, cause)
            }
            let civil = switch zone.local(stamp) { case .ok(let value): value; case .err(_): return 4 }
            let expected = time.date(year: ankara_word(bytes, cursor + 13, 2), month: Int(bytes[cursor + 15]), day: Int(bytes[cursor + 16]))
            let date = switch expected { case .ok(let value): value; case .err(_): return 5 }
            if info.offset.seconds() != expected_offset || info.daylight != (bytes[cursor + 12] == 1) ||
                civil.date != date || civil.time.hour() != Int(bytes[cursor + 17]) ||
                civil.time.minute() != Int(bytes[cursor + 18]) || civil.time.second() != Int(bytes[cursor + 19]) || civil.time.nanoseconds() != 67 {
                print(zone_index); print(sample); print(civil); print(info.offset.seconds()); return 6
            }
            switch zone.resolve(civil) {
                case .ok(let mapping):
                    switch mapping {
                        case .unique(let value): assert(value == stamp)
                        case .ambiguous(let first, let second): assert(first == stamp || second == stamp)
                        case .nonexistent: return 7
                    }
                case .err(let cause): print(zone_index); print(sample); print(cause); return 8
            }
            cursor += 20
        }
        zone_index += 1
    }
    print("timezone-reference-ok")
    return 67
}
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', type=Path, default=ROOT/'build/release/yugoc')
    parser.add_argument('--zoneinfo', type=Path, default=Path('/usr/share/zoneinfo'))
    parser.add_argument('--all', action='store_true', help='every TZif below the directory')
    parser.add_argument('--interpret', action='store_true')
    parser.add_argument('--bundle', action='store_true', help='load each name through tzdb instead of passing TZif bytes')
    parser.add_argument('--artifacts', type=Path, default=ROOT/'build/time-zone-reference')
    arguments = parser.parse_args()
    artifacts = arguments.artifacts
    artifacts.mkdir(parents=True, exist_ok=True)
    epoch = datetime(1970, 1, 1, tzinfo=timezone.utc)
    instants = [int((datetime(year, month, day, tzinfo=timezone.utc)-epoch).total_seconds())
                for year, month, day in [(1800, 1, 1), (1900, 1, 1), (1916, 6, 15),
                                         (1960, 1, 1), (1970, 1, 1), (2000, 2, 29),
                                         (2026, 3, 29), (2026, 10, 25), (2038, 1, 20)]]
    instants += [int((datetime(2026, month, day, hour, tzinfo=timezone.utc)-epoch).total_seconds())
                 for month in range(1, 13) for day, hour in [(1, 0), (15, 12), (28, 23)]]
    randomizer = random.Random(67)
    instants += [randomizer.randrange(-62135424000, 253402128000) for _ in range(40)]
    names = DEFAULT_ZONES
    if arguments.all:
        names = sorted(str(path.relative_to(arguments.zoneinfo)) for path in arguments.zoneinfo.rglob('*')
                       if path.is_file() and not set(path.relative_to(arguments.zoneinfo).parts) & {'posix', 'right'}
                       and path.read_bytes().startswith(b'TZif'))
    blob = bytearray()
    for name in names:
        raw = (arguments.zoneinfo/name).read_bytes()
        zone = ZoneInfo.from_file(io.BytesIO(raw), key=name)
        supplied = name.encode('ascii') if arguments.bundle else raw
        blob.extend(struct.pack('>I', len(supplied)))
        blob.extend(supplied)
        blob.extend(struct.pack('>I', len(instants)))
        for instant in instants:
            local = (epoch+timedelta(seconds=instant)).astimezone(zone)
            offset = int(local.utcoffset().total_seconds())
            daylight = 2 if local.tzname() == '-00' else int(local.dst() != timedelta(0))
            blob.extend(struct.pack('>qIBHBBBBB', instant, offset+100000, daylight, local.year,
                                    local.month, local.day, local.hour, local.minute, local.second))
    encoded = ''.join(f'\\x{byte:02X}' for byte in blob)
    source = artifacts/'belgrade_reference.yugo'
    program = PROGRAM
    if arguments.bundle:
        program = program.replace('import time\n', 'import time\nimport tzdb\n').replace(
            'time.time_zone_tzif(', 'tzdb.zone_bytes(')
    source.write_text(program + f'\nfunc belgrade_vectors() -> StaticBytes {{ return b"{encoded}" }}\n')
    results = {'zoneinfo': str(arguments.zoneinfo), 'bundle': arguments.bundle,
               'zones': names, 'instants': instants, 'runs': []}
    manifest = artifacts/'results.json'
    def run(argv, expected=0, timeout=300):
        completed = subprocess.run([str(x) for x in argv], cwd=ROOT, capture_output=True, text=True, timeout=timeout)
        results['runs'].append({'argv': [str(x) for x in argv], 'exit': completed.returncode,
                                'stdout': completed.stdout, 'stderr': completed.stderr})
        manifest.write_text(json.dumps(results, indent=2))
        if completed.returncode != expected:
            raise RuntimeError(results['runs'][-1])
    for optimization in ['-O0', '-O2']:
        binary = artifacts/('belgrade'+optimization)
        run([arguments.compiler, '-I', ROOT/'stdlib', optimization, '-Werror', source, '-o', binary])
        run([binary], expected=67)
    if arguments.interpret:
        run([arguments.compiler, '-I', ROOT/'stdlib', '--interpret', '--steps=1000000000', source], expected=67)
    print(f'{len(names)} zones × {len(instants)} independent samples passed; {manifest}')


if __name__ == '__main__':
    main()
