#!/bin/bash
# Download and build the solvers and checkers, at the versions used in the recorded run.
# Only the scripts in src/ need them. The Lean proof and lean/check_hashes.py do not.
# Needs git, make, gcc and g++.
set -eu
cd "$(dirname "$0")"
get() {   # folder, GitHub repository, commit
  [ -d "$1" ] || git init -q "$1"
  git -C "$1" fetch -q --depth 1 "https://github.com/$2.git" "$3"
  git -C "$1" -c advice.detachedHead=false checkout -q "$3"
}
get cadical   arminbiere/cadical     601d873c26b9061c6f35a5a39d59a18ed175010e
get kissat    arminbiere/kissat      33c079a734580d31b0b11ed1552e7579b00ffe95
get drat-trim marijnheule/drat-trim  2e3b2dc0ecf938addbd779d42877b6ed69d9a985
get cake_lpr  tanyongkiam/cake_lpr   2f20b1486c7c22d9e78417c6e956004b3f0bf1f2
(cd cadical && ./configure > /dev/null && make -j"$(nproc)" > /dev/null)
(cd kissat && ./configure > /dev/null && make -j"$(nproc)" > /dev/null)
# not with its Makefile, which current GCC versions reject
(cd drat-trim && gcc -std=gnu99 -O2 -o drat-trim drat-trim.c &&
  gcc -std=gnu99 -DLONGTYPE -O2 -o lrat-check lrat-check.c)
make -C cake_lpr
echo "ready:"
ls cadical/build/cadical kissat/build/kissat drat-trim/drat-trim drat-trim/lrat-check cake_lpr/cake_lpr cake_lpr/cake_lsr
