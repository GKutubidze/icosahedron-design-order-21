#!/bin/bash
# Independent re-check of one recorded subcase, three parts in parallel:
#   A  CaDiCaL again: the binary LRAT proof must have the recorded SHA-256
#   B  CaDiCaL with a text LRAT proof, checked by lrat-check
#   C  Kissat with a DRAT proof, checked by drat-trim (at most two at a time, for memory)
# usage: recheck_case.sh splitdir results.jsonl cube case tmpdir
T=$(dirname "$0")/../tools; d=$5/rc_$3_$4; mkdir -p "$d"; N="nice -n 19"; slot=$5/slot$(($3 % 2))
python3 - "$@" "$d" <<'PY'
import json, sys
split, res, cube, case, _, d = sys.argv[1:7]
r = next(r for r in map(json.loads, open(res)) if (r["cube"], r["case"]) == (int(cube), int(case)))
h, b = open(f"{split}/base_{int(cube):02d}.cnf").read().split("\n", 1); _, _, nv, nc = h.split()
open(d + "/f.cnf", "w").write(f"p cnf {nv} {int(nc)+len(r['units'])}\n" + b + "".join(f"{u} 0\n" for u in r["units"]))
open(d + "/want", "w").write(r["cnf_sha256"] + " " + r["proof_sha256"] + "\n")
PY
read wc wp < "$d/want"; mkfifo "$d/a" "$d/b"
A() { sha256sum < $d/a | cut -d' ' -f1 > $d/A & $N $T/cadical/build/cadical -q --unsat --lrat $d/f.cnf $d/a >/dev/null; wait; }
B() { $N $T/drat-trim/lrat-check $d/f.cnf $d/b > $d/B 2>&1 & $N $T/cadical/build/cadical -q --unsat --lrat --no-binary $d/f.cnf $d/b >/dev/null; wait; }
C() { $N $T/kissat/build/kissat -q $d/f.cnf $d/k.drat >/dev/null; echo $? > $d/K
      ( flock 9; $N $T/drat-trim/drat-trim $d/f.cnf $d/k.drat -t 20000 > $d/C 2>&1 ) 9> $slot; }
A & B & C & wait
out="cube $3 case $4:"
[ "$(sha256sum < $d/f.cnf | cut -d' ' -f1)" = $wc ] && out+=" cnf-hash ok,"  || out+=" CNF HASH DIFFERS,"
[ "$(cat $d/A)" = $wp ] && out+=" proof reproduced byte for byte," || out+=" PROOF HASH DIFFERS,"
out+=" lrat-check: $(grep -x 'c VERIFIED\|c NOT VERIFIED' $d/B), kissat exit $(cat $d/K), drat-trim: $(tr '\r' '\n' < $d/C | grep '^s ')"
echo "$out"; rm -rf "$d"
