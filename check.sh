#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD/build"
export LEAN_NUM_THREADS=1
root=QuaternaryA4118.Corollary
lean --run tools/AxScan.lean names.txt "$root" > scan.log
tail -1 scan.log
grep -q '^AXSCAN mods=250 .*axioms=\[\].*bad=0$' scan.log
grep -Fxq 'QuaternaryA4118.a4_11_8_le_56' names.txt
grep -Fxq 'QuaternaryA4118.a4_12_8_le_224' names.txt
grep -Fxq 'TriangleWitness.threeWitness' names.txt
test "$(wc -l < names.txt.roots)" -le 356
test "$(wc -c < names.txt.roots)" -lt 30000
set -f
leanexport "$root" -- $(cat names.txt.roots) > proof.ndjson
test -s proof.ndjson
if grep -Eq '^\{"(axiom|quot)"' proof.ndjson; then exit 1; fi
leanchecker --fresh "$root" &
fresh=$!
leanchecker --from-export proof.ndjson &
replay=$!
nanoda_bin tools/nanoda.json &
nano=$!
status=0
if wait "$fresh"; then echo FRESH_OK; else status=1; fi
if wait "$replay"; then echo REPLAY_OK; else status=1; fi
if wait "$nano"; then echo NANODA_OK; else status=1; fi
exit "$status"
