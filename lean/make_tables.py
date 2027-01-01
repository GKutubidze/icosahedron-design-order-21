#!/usr/bin/env python3
"""Write K21/Data.lean and K21/Witness.lean. Only reads step1/ and step3/.

Data.lean lists the 23 representatives and the 8,590 subcases. Witness.lean gives, for every
admissible block B0 and every admissible apex triple, an element of H that moves it to a listed
representative. Nothing here is trusted: Lean checks every witness (K21/TableB0.lean,
K21/TableB1.lean), and with it that the two lists in Data.lean are complete.

An element g of H is a number w < 4000 with digits (r0, s0, s1, r2, s2, r3, s3, sw) of sizes
(5, 2, 2, 5, 2, 5, 2, 2): g sends position k of pentagon P_i to position r_i + k (or r_i - k if
s_i = 1) of P_i, except that P2 and P3 are exchanged if sw = 1.
"""
import itertools, json, os

HERE = os.path.dirname(os.path.abspath(__file__))
reps = [r["q"] for r in json.load(open(f"{HERE}/../step1/orbits.json"))["reps"]]
cubes = json.load(open(f"{HERE}/../step3/split3/split.json"))["cubes"]
subs = [[tuple(s["apex"]) for s in c["subcases"]] for c in cubes]

def digits(w):
    out = []
    for n in (5, 2, 2, 5, 2, 5, 2, 2):
        out.append(w % n); w //= n
    return out

def perm(w):
    r0, s0, s1, r2, s2, r3, s3, sw = digits(w)
    g = [0]
    for i, (r, s) in enumerate([(r0, s0), (0, s1), (r2, s2), (r3, s3)]):
        j = {2: 3, 3: 2}.get(i, i) if sw else i
        g += [5 * j + 1 + ((r - k) % 5 if s else (r + k) % 5) for k in range(5)]
    return g

G = [perm(w) for w in range(4000)]
low = lambda r, s, j: (r - j - 1) % 5 if s else (r + j) % 5
PENT = {(5 * i + 1 + j, 5 * i + 1 + (j + d) % 5) for i in range(1, 4) for j in range(5) for d in (1, 4)}
RING = [8, 9] + list(range(11, 21))
APEX = [1, 2, 3, 4, 5] + list(range(11, 21))

# B0: if g(rep[j]) = Q[low(j)] for all j, then g^-1 moves the block with lower ring Q to the representative
wB0 = {}
for c, q in enumerate(reps):
    for w in range(4000):
        r, s = w % 5, w // 5 % 2
        Q = [0] * 5
        for j in range(5):
            Q[low(r, s, j)] = G[w][q[j]]
        wB0.setdefault(tuple(Q), (w, c))
rings = [q for q in itertools.permutations(RING, 5) if all((q[i], q[(i + 1) % 5]) not in PENT for i in range(5))]
assert len(rings) == 35320 == len(wB0) and set(rings) == set(wB0)

def b0(q):
    es = set()
    for i in range(5):
        for e in ((0, i + 1), (i + 1, (i + 1) % 5 + 1), (q[i], q[(i + 1) % 5]), (6, q[i]), (q[i], i + 1), (q[i], (i + 1) % 5 + 1)):
            es |= {e, e[::-1]}
    return es

def pack(ds, size):
    n = 0
    for d in reversed(ds):
        assert 0 <= d < size
        n = n * size + d
    return n

W0 = [pack([wB0[q][0] + 4096 * wB0[q][1] for q in rings if q[0] == a], 2 ** 17) for a in RING]
W1, total = [], 0
for c, q in enumerate(reps):
    bad = b0(q) | PENT
    free = lambda u, v: (u, v) not in bad
    asg = [(a, b, d) for a in APEX if free(7, a) and free(8, a)
           for b in APEX if b != a and free(8, b) and free(9, b) and free(b, a)
           for d in APEX if d not in (a, b) and free(9, d) and free(10, d) and free(d, b)]
    wit = {}
    for w in range(4000):
        r, s = w % 5, w // 5 % 2
        if all(G[w][q[j]] == q[low(r, s, j)] for j in range(5)):       # w fixes this block B0
            for i, ap in enumerate(subs[c]):
                im = tuple(G[w][v] for v in ap)
                wit.setdefault(im[::-1] if w // 10 % 2 else im, w + 4096 * i)
    assert set(wit) == set(asg) and len(asg) == cubes[c]["assignments"]
    total += len(asg)
    W1.append(pack([wit[x] for x in asg], 2 ** 23))
assert total == 21412

assert max(len(l) for l in subs) < 2 ** 11
REPPACK = pack([pack(q, 32) for q in reps], 2 ** 25)
SUBS = [pack([a + 32 * b + 1024 * d for a, b, d in l], 2 ** 15) for l in subs]

def case_list(l):
    """The triples of one cube, in lines of at most 99 characters."""
    lines, cur = [], "  ["
    for i, t in enumerate(l):
        piece = "(%d,%d,%d)" % t + (", " if i < len(l) - 1 else "]")
        if len(cur) + len(piece) > 99:
            lines.append(cur.rstrip())
            cur = "   "
        cur += piece
    return "\n".join(lines + [cur])

with open(f"{HERE}/K21/Data.lean", "w") as f:
    f.write('''/-!
# The list of subcases

The 23 representative blocks B0 and the 8,590 subcases, copied from `step1/orbits.json` and
`step3/split3/split.json` by `make_tables.py`. The order is the order of `step3/cases.csv`.
-/

namespace K21

/-- Lower ring `q0..q4` of the block B0 of each cube. -/
def reps : List (List Nat) :=
  [%s]

def rep (c : Fin 23) : List Nat := reps.getD c.val []

''' % ",\n   ".join("[" + ", ".join(map(str, q)) + "]" for q in reps))
    for c, l in enumerate(subs):
        f.write(f"def cases{c} : List (Nat × Nat × Nat) :=\n{case_list(l)}\n\n")
    f.write('''/-- **The subcases of cube `c`**: for each, the apexes in block 1 of the pentagon edges `78`, `89`
and `9-10`. -/
def subcases (c : Fin 23) : List (Nat × Nat × Nat) :=
  [%s].getD c.val []

end K21
''' % ", ".join(f"cases{c}" for c in range(23)))

with open(f"{HERE}/K21/Witness.lean", "w") as f:
    f.write('''/-!
# Witness tables

Written by `make_tables.py`; every entry is checked in `K21/TableB0.lean` and `K21/TableB1.lean`.
Nothing about these numbers is assumed.
-/

namespace K21

/-- For each admissible lower ring `(a, b, c, d, e)` of B0, in lexicographic order, 17 bits: a
symmetry `w` (12 bits) and a cube (5 bits). One number for each `a` in `8, 9, 11, ..., 20`. -/
def witB0 : List Nat :=
  [%s]

/-- For each cube and each admissible apex triple, in lexicographic order, 23 bits: a symmetry `w`
(12 bits) that fixes the block B0 of the cube, and the number of a subcase (11 bits). -/
def witB1 : List Nat :=
  [%s]

/-- The list `reps`, 25 bits each (5 for each point). -/
def repPack : Nat := %s

/-- The lists `subcases c`, 15 bits for each triple. -/
def subPack : List Nat :=
  [%s]

end K21
''' % (",\n   ".join(map(hex, W0)), ",\n   ".join(map(hex, W1)), hex(REPPACK), ",\n   ".join(map(hex, SUBS))))
print("rings", len(rings), "apex triples", total, "bytes", os.path.getsize(f"{HERE}/K21/Witness.lean"))
