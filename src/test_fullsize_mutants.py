#!/usr/bin/env python3
"""Does test_fullsize.py notice encoder bugs of the dangerous kind (false UNSAT)?
Each mutant changes one place of encode.py so that it rejects correct structure.
usage: test_fullsize_mutants.py number tmpdir   (number 0..15)"""
import os, sys
from test_fullsize import run, HERE_SRC
M = [  # name, cube, old text, new text
 ("C5: exactly 11 vertices", 0, "F.add(s[12])\n        F.add(-s[13])", "F.add(s[11])\n        F.add(-s[12])"),
 ("C5: exactly 13 vertices", 0, "F.add(s[12])\n        F.add(-s[13])", "F.add(s[13])"),
 ("C6: at most 3 blocks per vertex", 0, "itertools.combinations(B, r + 1)", "itertools.combinations(B, r)"),
 ("C6: at least 5 blocks per vertex", 0, "itertools.combinations(B, k - r + 1)", "itertools.combinations(B, k - r)"),
 ("C2: counter forgets vertex 20", 0, "for w in V if w != v], 6)", "for w in V if w not in (v, 20)], 6)"),
 ("C2: at most 4 neighbours", 0, "F.add(-s[6])", "F.add(-s[5])"),
 ("C4: at most one triangle", 0, "itertools.combinations(ts, 3)", "itertools.combinations(ts, 2)"),
 ("C4: third common neighbour demanded", 0, "F.add(y[u, v], *(ts[:i] + ts[i + 1:]))", "F.add(y[u, v], *ts[:i], *ts[i + 3:])"),
 ("C7: membership of w forgotten", 0, "F.add(-A, -m[w, b], x[(u, w), b]", "F.add(-A, x[(u, w), b]"),
 ("C7: antipodes adjacent", 0, "F.add(-A, -x[(u, v), b])", "F.add(-A, x[(u, v), b])"),
 ("N1: pentagram instead of pentagon", 0, "p[(j + 1) % 5]), i]", "p[(j + 2) % 5]), i]"),
 ("N1: vertex 20 banned from blocks 4-6", 0, "F.add(-m[0, b])", "F.add(-m[0, b]); F.add(-m[20, b])"),
 ("N3: order reversed", 0, "F.add(*pre, p, -q)", "F.add(*pre, -p, q)"),
 ("N4: n at most 0", 16, "for p, q in itertools.combinations(hs, 2):\n                        F.add(-p, -q)", "for p in hs:\n                        F.add(-p)"),
 ("N4: n at least 1 forgets q = 20", 5, "F.add(-a[v, z, b], y[v, z], *hs)", "F.add(-a[v, z, b], y[v, z], *hs[:-1])"),
 ("N4: S true for different blocks only", 16, "F.add(-x[(v, z), b], -x[(v, q), b], c)", "F.add(-x[(v, z), b], -x[(v, q), b], -c)"),
]
name, cube, old, new = M[int(sys.argv[1])]
src = open(HERE_SRC + "/encode.py").read(); assert src.count(old) == 1, name
ns = {"__name__": "mutant"}; exec(src.replace(old, new), ns)
r = run(cube, 2, sys.argv[2], enc=ns["encode"], on_disk=False)
caught = r["UNEXCUSED"] > 0 or r.get("solver SAT", 0) < r["structures"]
print(f"{'caught' if caught else 'MISSED'}: {name} (unexplained false clauses {r['UNEXCUSED']}, solver SAT {r.get('solver SAT', 0)}/{r['structures']})")
