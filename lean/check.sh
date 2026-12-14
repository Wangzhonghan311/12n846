#!/bin/bash
# The pinned toolchain, Mathlib and its dependency cache must be available.
set -eu
cd "$(dirname "$0")"
if [ -x "$HOME/.elan/bin/lean" ]; then export PATH="$HOME/.elan/bin:$PATH"; fi
export LEAN_NUM_THREADS=2
logdir="$(mktemp -d)"
trap 'rm -f "$logdir/audit" "$logdir/checks" "$logdir/replay"; rmdir "$logdir"' EXIT
lean --version
lake --version
lake --no-cache build Paper
lake --no-cache env lean Audit.lean > "$logdir/audit" || { cat "$logdir/audit"; exit 1; }
cat "$logdir/audit"
lake --no-cache env lean Checks.lean > "$logdir/checks" || { cat "$logdir/checks"; exit 1; }
cat "$logdir/checks"
python3 - "$logdir/audit" "$logdir/checks" <<'PY'
import sys, re
from pathlib import Path
s,tests=(Path(f).read_text() for f in sys.argv[1:])
def deps(t):
    found=dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",t))
    for name in re.findall(r"'([^']+)' does not depend on any axioms",t):
        found[name]=''
    return {name:{i.strip().rstrip('✝') for i in raw.split(',') if i.strip()} for name,raw in found.items()}
found=deps(s)
expected=set(re.findall(r"^#print axioms (\S+)",Path('Audit.lean').read_text(),re.M))
if len(expected)!=83 or set(found)!=expected: raise SystemExit('incomplete audit '+str(expected.symmetric_difference(found)))
base={'propext','Classical.choice','Quot.sound'}
uses_native={'Knot846.arithmetic_checked','Knot846.obstruction','Knot846.no_norm_data','Knot846.no_order_data',
             'Paper.infinite_order','Paper.no_disk','Paper.no_KL'}
native={'Knot846.arithmetic_checked._native.native_decide.ax_1_1'}
for name,vals in found.items():
    if vals-base != (native if name in uses_native else set()):
        raise SystemExit(f'unexpected dependencies for {name}: {vals-base}')
if found['Paper.dt_check']: raise SystemExit('unexpected dependencies for dt_check')
if 'sorryAx' in s+tests or 'warning:' in s+tests: raise SystemExit('warning or sorryAx found')
checks=deps(tests)
if set(checks)!={'empty_case','empty_order','constant_rejected','Paper.unknot_bounds'} or any(vals-base for vals in checks.values()):
    raise SystemExit('unexpected control declarations or dependencies')
if len(re.findall(r'^#guard ',Path('Checks.lean').read_text(),re.M))!=14: raise SystemExit('missing control')
print('Audited',len(found),'declarations. Seven use one shared compiler-backed decision.')
print('Passed 14 executable controls, both zero-copy tests, the standard unknot and the constant-disk test.')
PY
for lib in Knot846 Paper; do
    lake --no-cache env leanchecker --verbose "$lib" >> "$logdir/replay" 2>&1 || { cat "$logdir/replay"; exit 1; }
done
cat "$logdir/replay"
python3 - "$logdir/replay" <<'PY'
import re,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text()
roots={'Knot846','Paper'}
expected=roots|{p.parent.name+'.'+p.stem for root in roots for p in Path(root).glob('*.lean')}
replayed=set(re.findall(r'^replaying (\S+)',s,re.M))
if len(expected)!=39 or replayed!=expected:
    raise SystemExit('incomplete replay '+str(expected.symmetric_difference(replayed)))
print('Passed kernel replay of all',len(expected),'project modules.')
PY
