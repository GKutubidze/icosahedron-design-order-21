#!/bin/bash
# usage: cover_check.sh splitdir cube   -- certify that the subcase list of a cube is exhaustive
T=$(dirname "$0")/../tools; f=$1/cover_$2
nice -n 19 $T/cadical/build/cadical -q --lrat --no-binary $f.cnf $f.lrat >/dev/null
echo "cover $2: cake_lpr: $($T/cake_lpr/cake_lpr $f.cnf $f.lrat) | lrat-check: $($T/drat-trim/lrat-check $f.cnf $f.lrat 2>&1 | grep -x 'c VERIFIED') | $(stat -c %s $f.lrat) bytes"
