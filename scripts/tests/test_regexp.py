#!/usr/bin/env python3
"""Exhaustive small-input regexp oracle plus seeded malformed-pattern stress.

The reference evaluates sets of endpoints directly, including context assertions.
It shares neither automaton construction nor the library's matching algorithm.
All generated files/logs stay under the requested ignored build directory.
"""
import argparse
import functools
import itertools
import json
import random
import subprocess
from pathlib import Path


def pattern(node):
    kind, *args = node
    if kind == 'lit':
        return args[0]
    if kind == 'empty':
        return ''
    if kind == 'cat':
        return '(' + pattern(args[0]) + ')(' + pattern(args[1]) + ')'
    if kind == 'alt':
        return '(' + pattern(args[0]) + '|' + pattern(args[1]) + ')'
    if kind == 'star':
        return '(' + pattern(args[0]) + ')*'
    if kind == 'repeat':
        return '(' + pattern(args[0]) + '){0,2}'
    return {'ahead': '(?=', 'not_ahead': '(?!', 'behind': '(?<=',
            'not_behind': '(?<!'}[kind] + pattern(args[0]) + ')'


def endpoints(node, word):
    @functools.lru_cache(None)
    def evaluate(tree, position):
        kind, *args = tree
        if kind == 'empty':
            return frozenset([position])
        if kind == 'lit':
            return frozenset([position + 1]) if word.startswith(args[0], position) else frozenset()
        if kind == 'alt':
            return evaluate(args[0], position) | evaluate(args[1], position)
        if kind == 'cat':
            return frozenset(end for middle in evaluate(args[0], position)
                             for end in evaluate(args[1], middle))
        if kind in ('star', 'repeat'):
            result = {position}
            frontier = {position}
            for _ in range(len(word) + 1 if kind == 'star' else 2):
                following = {end for start in frontier for end in evaluate(args[0], start)}
                if kind == 'star':
                    following -= result
                result.update(following)
                frontier = following
                if not frontier:
                    break
            return frozenset(result)
        if kind in ('ahead', 'not_ahead'):
            yes = bool(evaluate(args[0], position))
        else:
            yes = any(position in evaluate(args[0], start) for start in range(position + 1))
        if kind.startswith('not_'):
            yes = not yes
        return frozenset([position]) if yes else frozenset()
    return evaluate


def literal(text):
    return json.dumps(text, ensure_ascii=False)


def generated(seed, cases, mutations):
    rng = random.Random(seed)
    def tree(depth, bounded=False):
        if depth == 0:
            return rng.choice([('lit', 'a'), ('lit', 'b'), ('empty',)])
        kind = rng.choice(['lit', 'empty', 'cat', 'alt', 'repeat', 'ahead',
                           'not_ahead', 'behind', 'not_behind'] + ([] if bounded else ['star']))
        if kind == 'lit':
            return ('lit', rng.choice('ab'))
        if kind == 'empty':
            return ('empty',)
        if kind in ('cat', 'alt'):
            return (kind, tree(depth - 1, bounded), tree(depth - 1, bounded))
        return (kind, tree(depth - 1, bounded or kind in ('behind', 'not_behind')))
    nodes = [('cat', ('star', ('alt', ('lit', 'a'), ('empty',))), ('lit', 'b'))]
    seen = {nodes[0]}
    while len(nodes) < cases:
        node = tree(3)
        if node not in seen:
            seen.add(node)
            nodes.append(node)
    words = [''.join(chars) for n in range(4) for chars in itertools.product('ab', repeat=n)]
    lines = ['import core', 'import regexp', 'import test', 'import text', '''
func ohrid_reference(_ ohrid: borrowing regexp.Regex, _ nis: StaticString, _ ohrid_full: Bool, _ ohrid_any: Bool) {
    var bursa = test.expect_ok(ohrid.matcher(text.literal(nis), allocator: core.system_allocator()))
    let kotor = test.expect_ok(bursa.full_match())
    var tara = false
    if let _ = kotor { tara = true }
    test.expect_equal(tara, ohrid_full)
    test.expect_equal(test.expect_ok(bursa.is_match()), ohrid_any)
}
''']
    for i, node in enumerate(nodes):
        lines.append(f'@test func belgrade_reference_{i}() {{')
        lines.append(f'    let ohrid = test.expect_ok(regexp.compile(text.literal({literal(pattern(node))}), allocator: core.system_allocator()))')
        for word in words:
            evaluate = endpoints(node, word)
            full = len(word) in evaluate(node, 0)
            any_match = any(evaluate(node, start) for start in range(len(word) + 1))
            lines.append(f'    ohrid_reference(ohrid, {literal(word)}, {str(full).lower()}, {str(any_match).lower()})')
        lines.append('}')
    lines.append('''
func ankara_mutation(_ ankara: StaticString) {
    let ankara_limits = regexp.CompileLimits(pattern_bytes: 4096, nesting: 32, captures: 16, states: 2048, memory_bytes: 1048576)
    let ankara_outcome = regexp.compile(text.literal(ankara), allocator: core.system_allocator(), limits: ankara_limits)
    switch consume ankara_outcome {
    case .err(let ankara_error):
        test.expect_true(ankara_error.range.start >= 0 && ankara_error.range.end >= ankara_error.range.start, "bounded pattern range")
        test.expect_true(ankara_error.range.end <= text.byte_count(text.literal(ankara)), "range within pattern")
    case .ok(let ohrid):
        let belgrade = text.literal("ab aaaaaaaab!")
        let ankara_setup = ohrid.matcher(belgrade, allocator: core.system_allocator(), limits: regexp.MatchLimits(work: 200000))
        switch consume ankara_setup {
        case .err(let ankara_error):
            test.expect_true(ankara_error.kind == .work_limit || ankara_error.kind == .memory_limit, "bounded ankara_setup")
        case .ok(var nis):
            var bursa = 0
            while true {
                switch nis.next() {
                case .err(let ankara_error): test.expect_equal(ankara_error.kind, regexp.ErrorKind.work_limit); return
                case .ok(let ankara_found):
                    if let ankara_match = ankara_found {
                        test.expect_true(ankara_match.range().start >= 0 && ankara_match.range().end <= text.byte_count(belgrade), "bounded result")
                    } else { return }
                }
                bursa += 1
                test.expect_true(bursa <= text.byte_count(belgrade) + 1, "empty matches make progress")
            }
        }
    }
}
''')
    corpus = [pattern(node) for node in nodes] + [r'(?<city>\p{Letter}+)', r'\u{10FFFF}',
            r'[a-z\d]+', r'\X(?=!)', '(?<x>a)(?<x>b)', '(a{999999}){999999}',
            '(' * 256, '[' * 256, r'\u{FFFFFFFFFFFFFFFF}', '\\']
    symbols = 'ab()[]{}*+?|\\<>!=012679,^-$.pxu'
    for batch in range((mutations + 31) // 32):
        lines.append(f'@test func ankara_mutations_{batch}() {{')
        for i in range(batch * 32, min(mutations, (batch + 1) * 32)):
            text = rng.choice(corpus)
            for _ in range(rng.randint(1, 4)):
                offset = rng.randrange(len(text) + 1)
                text = text[:offset] + rng.choice(symbols) + text[offset + rng.randrange(2):]
            lines.append(f'    ankara_mutation({literal(text)})')
        lines.append('}')
    return '\n'.join(lines) + '\n', len(words) * len(nodes) * 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', type=Path, default=Path('build/release/yugoc'))
    parser.add_argument('--output', type=Path, default=Path('build/regexp/reference'))
    parser.add_argument('--mode', choices=['interpret', 'O0', 'O2'], default='interpret')
    parser.add_argument('--seed', type=int, default=67)
    parser.add_argument('--cases', type=int, default=100)
    parser.add_argument('--mutations', type=int, default=512)
    parser.add_argument('--timeout', type=int, default=300)
    args = parser.parse_args()
    if not 1 <= args.cases <= 1000 or not 0 <= args.mutations <= 20000 or not 1 <= args.timeout <= 3600:
        parser.error('cases must be 1..1000, mutations 0..20000, timeout 1..3600')
    args.output.mkdir(parents=True, exist_ok=True)
    code, comparisons = generated(args.seed, args.cases, args.mutations)
    path = args.output / 'reference.yugo'
    path.write_text(code)
    command = [str(args.compiler.resolve()), '--test', str(path.resolve())]
    command += ['--interpret', '--leaks=fail'] if args.mode == 'interpret' else ['-' + args.mode, '--test-timeout', '30']
    result = subprocess.run(command, capture_output=True, text=True, timeout=args.timeout)
    (args.output / 'run.log').write_text(result.stdout + result.stderr)
    report = {'seed': args.seed, 'comparisons': comparisons, 'mutations': args.mutations,
              'mode': args.mode, 'command': command, 'exit_code': result.returncode}
    (args.output / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report))
    if result.returncode:
        print((result.stdout + result.stderr)[-12000:])
        raise SystemExit(result.returncode)


if __name__ == '__main__':
    main()
