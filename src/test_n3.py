#!/usr/bin/env python3
"""Direct test of N3, the ordering of blocks 4, 5, 6 (usage: test_n3.py tmpdir).

N3 is harmless only if EVERY triple of vertex sets can be put in an accepted order.
So: take the N3 clauses alone, fix the three membership rows, and compare the solver
with Python's own lexicographic comparison, for all 6 orders of many triples. Triples
are random 12-subsets of {1..20}, near-identical ones, and ones with equal rows."""
import itertools, os, random, subprocess, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from encode import encode
path = sys.argv[1] + "/n3.cnf"
A, B = encode(21), encode(21, sym=True)
n3, m = B[0].clauses[len(A[0].clauses):], B[3]
assert B[0].clauses[:len(A[0].clauses)] == A[0].clauses and A[3] == m      # N3 only adds clauses at the end
used = {abs(l) for c in n3 for l in c}
assert {l for l in used if l <= A[0].n} == {m[v, b] for v in range(1, 21) for b in (4, 5, 6)}
ren = {v: i for i, v in enumerate(sorted(used), 1)}
base = [" ".join(str(ren[abs(l)] * (1 if l > 0 else -1)) for l in c) + " 0" for c in n3]
def accepted(rows):
    u = [f"{ren[m[v, b]] * (1 if v in rows[b - 4] else -1)} 0" for b in (4, 5, 6) for v in range(1, 21)]
    open(path, "w").write(f"p cnf {len(ren)} {len(base) + len(u)}\n" + "\n".join(base + u) + "\n")
    return {10: True, 20: False}[subprocess.run([HERE + "/../tools/cadical/build/cadical", "-q", "-n", path], stdout=subprocess.DEVNULL).returncode]
rnd, tally, full = random.Random(7), Counter(), list(range(1, 21))
def near(s):
    a, b = rnd.choice(sorted(s)), rnd.choice(sorted(set(full) - s)); return (s - {a}) | {b}
for i in range(400):
    r = [frozenset(rnd.sample(full, 12)) for _ in range(3)]
    if i % 4 == 1: r[1] = near(r[0]); r[2] = near(r[1])
    if i % 4 == 2: r[1] = r[0]
    if i % 4 == 3: r[1] = r[2] = r[0]
    vec = lambda s: [v in s for v in full]; some = False
    for p in set(itertools.permutations(r)):
        want = vec(p[0]) >= vec(p[1]) >= vec(p[2]); got = accepted(p); some |= got
        assert got == want, (sorted(map(sorted, p)), got, want)
        tally["accepted" if got else "rejected"] += 1
    assert some, "a triple has no accepted order"
print(f"N3: {len(n3)} clauses; 400 triples, every one has an accepted order; orders {dict(tally)}, all as predicted")
