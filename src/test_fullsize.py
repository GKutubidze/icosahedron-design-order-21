#!/usr/bin/env python3
"""Full-size test of the production formulas: 7 blocks, every vertex in exactly 4.

A decomposition of K_21 is not available to test with, and a partial packing leaves the
clauses about missing blocks unused. This test uses seven genuine icosahedra on 21
points. B0 is the representative of the cube, B1..B3 are edge-disjoint from it and from
each other in normal position, and B4..B6 are put on vertex sets that bring every vertex
to exactly 4 blocks. Some edges are then covered twice or not at all ("bad" edges);
annealing keeps them few.

All variables x, y, m, t, a, S, h get the values read off the graphs. Every clause of
base_XX.cnf that is false for these values must have a good excuse:
  - C1, C3, C4 or the definition of S: it contains a variable of a bad edge
  - N4: the clause is about a flag whose n(v,b), counted on the graph, is not allowed
Anything else would be a clause that rejects correct structure, i.e. an encoding bug.
C2, C5, C6, C7, N1, N2, N3 get no excuse at all. The clauses with auxiliary variables
(counters, order) and all remaining clauses are then given to CaDiCaL: must be SAT.
Control: exchange one vertex of B5, so that one vertex is in 3 blocks and one in 5.
This must produce violated clauses without excuse.

usage: test_fullsize.py cube repetitions tmpdir
"""
import itertools, json, math, os, random, subprocess, sys
from collections import Counter
from test_pipeline import V, K, E, P, REPS, SPLIT, ROOT, block_from_ring, nbrs, antipode, name_blocks
from encode import encode

HERE_SRC = os.path.dirname(os.path.abspath(__file__))
ICO = [(0, i) for i in range(1, 6)] + [(11, i) for i in range(6, 11)]
for i in range(5):
    j = (i + 1) % 5
    ICO += [(1 + i, 1 + j), (6 + i, 6 + j), (1 + i, 6 + i), (1 + j, 6 + i)]
TOUCH = [[e for e in ICO if v in e] for v in range(12)]
verts = lambda es: {u for e in es for u in e}

def structure(cube, rnd, steps=60000):
    first = {tuple(e) for e in REPS[cube]["edges"]}
    while True:                                                 # B0..B3, edge-disjoint
        adj = {v: set(V) - {v} for v in V}
        def cut(es):
            for a, b in es: adj[a].discard(b); adj[b].discard(a)
        for r in P: cut([E(0, u) for u in r] + [E(r[i], r[(i + 1) % 5]) for i in range(5)])
        blocks = []
        for r in P:
            es = block_from_ring(adj, 0, r, rnd) if blocks else first
            if es is None: break
            cut(es); blocks.append(es)
        if len(blocks) == 4: break
    need = {v: 4 - sum(v in verts(es) for es in blocks) for v in range(1, 21)}
    cap, sets = [12] * 3, [[], [], []]                          # B4..B6: vertex sets
    for v in sorted(need, key=lambda v: (-need[v], rnd.random())):
        for c in sorted(range(3), key=lambda c: (-cap[c], rnd.random()))[:need[v]]: sets[c].append(v); cap[c] -= 1
    assert cap == [0, 0, 0] and all(len(set(s)) == 12 for s in sets)
    for s in sets: rnd.shuffle(s)
    mult = Counter(e for es in blocks for e in es)
    for s in sets: mult.update(E(s[a], s[b]) for a, b in ICO)
    for step in range(steps):                                   # anneal double coverage away
        T = 0.8 * (1 - step / steps) + 0.05
        s = rnd.choice(sets); p, q = rnd.sample(range(12), 2)
        es = {tuple(e) for e in TOUCH[p] + TOUCH[q]}
        old = [E(s[a], s[b]) for a, b in es]; s[p], s[q] = s[q], s[p]; new = [E(s[a], s[b]) for a, b in es]
        d = 0
        for e in old: mult[e] -= 1; d -= mult[e] >= 1
        for e in new: d += mult[e] >= 1; mult[e] += 1
        if d > 0 and rnd.random() >= math.exp(-d / T):
            for e in new: mult[e] -= 1
            for e in old: mult[e] += 1
            s[p], s[q] = s[q], s[p]
    return name_blocks(blocks + [{E(s[a], s[b]) for a, b in ICO} for s in sets])

def values(B, F, x, y, m, t, edges):
    val = {y[e]: False for e in edges}
    for e in edges:
        for b in range(K): val[x[e, b]] = e in B[b]
    for (v, b), l in m.items(): val[l] = v in verts(B[b])
    for T, l in t.items(): val[l] = any(all(e in es for e in itertools.combinations(sorted(T), 2)) for es in B)
    N4 = getattr(F, "n4", None); n = {}
    if N4:
        anti = {(v, b): antipode(es, v) for b, es in enumerate(B) for v in verts(es)}
        same = lambda v, z, q: any(E(v, z) in es and E(v, q) in es for es in B)
        for (v, z, q), l in N4["S"].items(): val[l] = same(v, z, q)
        for (v, z, b), l in N4["a"].items(): val[l] = anti.get((v, b)) == z
        for (v, z, q, b), l in N4["h"].items(): val[l] = anti.get((v, b)) == z and E(z, q) in B[b] and same(v, z, q)
        n = {(v, b): sum(same(v, z, q) for q in nbrs(B[b], z)) for (v, b), z in anti.items()}
    return val, n

def run(cube, reps, tmp, enc=encode, on_disk=True):
    info = SPLIT[cube]; allowed = set(info["allowed"]); restricted = allowed != {0, 1, 2}
    F, x, y, m, t, edges, _ = enc(21, cube=REPS[cube]["edges"], sym=True, allowed=allowed if restricted else None)
    lines = [" ".join(map(str, c)) + " 0" for c in F.clauses]
    assert not on_disk or lines == open(f"{ROOT}step3/split3/base_{cube:02d}.cnf").read().split("\n")[1:-1]   # we test the production file
    about, hflag = {}, {}                                                      # variable -> edges / flag
    for e in edges:
        about[y[e]] = {e}
        for b in range(K): about[x[e, b]] = {e}
    for T, l in t.items(): about[l] = set(itertools.combinations(sorted(T), 2))
    if restricted:
        for (v, z, q), l in F.n4["S"].items(): about[l] = {E(v, z), E(v, q)}
        for (v, z, q, b), l in F.n4["h"].items(): hflag[l] = (v, b)
    never, tot = None, Counter()
    def violated(val): return [i for i, c in enumerate(F.clauses) if all(abs(l) in val for l in c) and not any(val[abs(l)] == (l > 0) for l in c)]
    def excuse(c, bad, n):
        fl = {hflag[abs(l)] for l in c if abs(l) in hflag}
        if fl and all(abs(l) in hflag for l in c) and len(c) == 2 and len(fl) == 1: return n.get(next(iter(fl)), 1) >= 2 and 2 not in allowed
        if sum(l in hflag for l in c) > 1: return n.get(next(iter(fl)), 1) == 0 and 0 not in allowed      # "some h is true"
        return any(about.get(abs(l), set()) & bad for l in c)
    for rep in range(reps):
        rnd = random.Random(1000 * cube + rep); B = structure(cube, rnd)
        mult = Counter(e for es in B for e in es); bad = {e for e in edges if mult[e] != 1}
        assert len(B) == 7 and sum(mult.values()) == 210 and Counter(v for es in B for v in verts(es)) == Counter({v: 4 for v in V})
        val, n = values(B, F, x, y, m, t, edges); viol = violated(val)
        tot["structures"] += 1; tot["bad edges"] += len(bad); tot["excused"] += len(viol)
        tot["UNEXCUSED"] += sum(not excuse(F.clauses[i], bad, n) for i in viol)
        never = set(viol) if never is None else never & set(viol)
        drop = set(viol); path = f"{tmp}/full_{cube}_{rep}.cnf"
        with open(path, "w") as f:
            f.write(f"p cnf {F.n} {len(lines) - len(drop) + len(val)}\n" + "\n".join(l for i, l in enumerate(lines) if i not in drop) + "\n" + "".join(f"{v if w else -v} 0\n" for v, w in val.items()))
        r = subprocess.run(["nice", "-n", "19", ROOT + "tools/cadical/build/cadical", "-q", "-n", "-t", "60", path], stdout=subprocess.DEVNULL).returncode; os.remove(path)
        tot["solver SAT" if r == 10 else f"SOLVER CODE {r}"] += 1
        u = rnd.choice(sorted(verts(B[5]))); w = rnd.choice(sorted(set(range(1, 21)) - verts(B[5])))      # control
        C = B[:5] + [{E(*(w if a == u else a for a in e)) for e in B[5]}] + B[6:]
        val, n = values(C, F, x, y, m, t, edges); mult = Counter(e for es in C for e in es); bad = {e for e in edges if mult[e] != 1}
        tot["control caught"] += any(not excuse(F.clauses[i], bad, n) for i in violated(val))
    return dict(cube=cube, clauses=len(lines), false_in_every_structure=len(never), **tot)

if __name__ == "__main__": print(json.dumps(run(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3])), flush=True)
