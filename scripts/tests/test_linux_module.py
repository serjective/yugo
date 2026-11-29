#!/usr/bin/env python3
"""Linux kernel module smoke test: a Yugo object built with
--target=arm64-linux-kernel is linked into a module by Kbuild, loaded, checked and unloaded.
--runner-json is an argv prefix for a Linux machine with kernel headers and sudo (for example
["limactl", "shell", "default", "--"]); it must see this tree's paths. Only the non-trapping
path runs: a trap calls BUG(), which would oops the machine's kernel.
"""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
parser = argparse.ArgumentParser()
parser.add_argument('--compiler', type=Path, default=ROOT / 'build/release/yugoc')
parser.add_argument('--runner-json', default='["limactl", "shell", "default", "--"]')
args = parser.parse_args()
runner = json.loads(args.runner_json)
if not isinstance(runner, list) or not all(isinstance(item, str) for item in runner):
    parser.error('--runner-json must be an array of argument strings')

def run(command, code=0, timeout=300):
    result = subprocess.run([str(x) for x in command], capture_output=True, timeout=timeout)
    if result.returncode != code:
        raise RuntimeError(f'{command!r}: exit {result.returncode}\n{result.stdout!r}\n{result.stderr!r}')
    return result

MACHINE = r'''
set -eu
echo "yugo-machine $(uname -r)"
source="$1"; work="$HOME/yugo-module-test/$2"
rm -rf "$work"; mkdir -p "$work"; cp "$source"/* "$work"; cd "$work"
make -C "/lib/modules/$(uname -r)/build" M="$work" modules > build.log 2>&1 || { tail -20 build.log; exit 3; }
modinfo -F kotor kotor_test.ko | sed 's/^/modinfo kotor=/'
sudo dmesg --clear
sudo insmod kotor_test.ko
sudo rmmod kotor_test
sudo dmesg | grep -E 'kotor|yugo|unsupported|Unknown symbol' || true
'''
MAKEFILE = '''obj-m := kotor_test.o
kotor_test-y := kotor_glue.o kotor_part.o
ccflags-y := -I{include}
targets += kotor_part.o
$(obj)/kotor_part.o: $(src)/kotor_part.yobj FORCE
\t$(call if_changed,copy)
'''
with tempfile.TemporaryDirectory(prefix='linux-module-', dir=ROOT / 'build') as tmp:
    tmp = Path(tmp)
    for optimization in ('-O0', '-O2'):
        stage = tmp / optimization.strip('-')
        stage.mkdir()
        report = stage / 'kotor.stack.json'
        run([args.compiler, '--target=arm64-linux-kernel', optimization, '-g0',
             '--branch-protection=pac-ret', '-c', '-Werror', f'--stack-usage={report}',
             ROOT / 'tests/fixtures/linux_module/kotor_module.yugo', '-o', stage / 'kotor_part.yobj'])
        functions = {f['symbol']: f for f in json.loads(report.read_text())['functions']}
        assert json.loads(report.read_text())['limit'] == 2048, report.read_text()
        assert all(f['frame'] <= 2048 for f in functions.values()), report.read_text()
        assert 'kotor_bare_text' in functions, report.read_text()
        (stage / 'kotor_glue.c').write_text((ROOT / 'tests/fixtures/linux_module/kotor_glue.c').read_text())
        (stage / 'Makefile').write_text(MAKEFILE.format(include=ROOT / 'include'))
        loaded = run(runner + ['bash', '-c', MACHINE, 'yugo-module', str(stage),
                               optimization.strip('-')])
        log = loaded.stdout.decode()
        # A stopped Lima machine runs nothing and still exits 0.
        if 'yugo-machine' not in log:
            raise RuntimeError(f'the runner produced no output (is the machine running?): {log!r}')
        assert 'kotor value=67' in log and 'kotor unloaded' in log, log
        assert 'kotor table=67 owner=1 init=67' in log, log
        assert 'modinfo kotor=67' in log, log
        assert 'kotor mmio=67' in log, log
        assert 'kotor header size=7 mode=3 length=67 flags=9 irq=67' in log, log
        assert 'kotor bare=67 text=67 43 live=0' in log, log
        assert 'unsupported' not in log and 'Unknown symbol' not in log, log
        print(f'{optimization}: module loaded its Yugo table, printed value=67 and unloaded')
print('Linux module smoke: O0 and O2 passed')
