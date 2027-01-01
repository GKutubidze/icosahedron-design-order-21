#!/usr/bin/env python3
"""Two-sided unit test of constraint N4 (usage: test_n4.py tmpdir seeds).

(A) Take random 4-block packings of K_21 found WITHOUT N4. Compute x, y, m, t, a, S, h
    directly from the graph, evaluate every clause of the N4 formula that uses only
    these variables, and require that the violated clauses are exactly one clause per
    flag with a forbidden n(v,b). So N4 rejects what it should and nothing else.
(B) Let the solver find packings WITH N4 and check directly that every n(v,b) is allowed."""
import itertools, random, subprocess, sys, os
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from encode import encode
tmp, seeds, k, V = sys.argv[1], int(sys.argv[2]), 4, range(21)

def solve(F, extra, name, *opt):
    c = F.clauses; F.clauses = c + extra; F.write(f"{tmp}/{name}.cnf"); F.clauses = c
    r = subprocess.run([HERE + "/../tools/cadical/build/cadical", "-q", *opt, f"{tmp}/{name}.cnf"], capture_output=True, text=True)
    return r.returncode, {int(w) for l in r.stdout.splitlines() if l[:2] == "v " for w in l.split()[1:]}

def colouring(edges, x, mod):
    col = {}
    for e in edges:
        for b in range(k):
            if x[e, b] in mod: col[e] = col[e[::-1]] = b
    return col

def flags(col):
    """{(v,z,b): n(v,b)} for all flags with vz covered, and the antipodes."""
    n, anti = {}, {}
    for b in range(k):
        N = {v: {w for w in V if col.get((v, w)) == b} for v in V}
        U = [v for v in V if N[v]]
        for v in U:
            z, = [w for w in U if w != v and w not in N[v] and not N[w] & N[v]]
            anti[v, b] = z
            if (v, z) in col: n[v, z, b] = sum(col.get((v, q)) == col[v, z] for q in N[z])
    return n, anti

plain = encode(21, k, relaxed=True)
enc = {"01": encode(21, k, relaxed=True, allowed={0, 1}), "1": encode(21, k, relaxed=True, allowed={1}),
       "12": encode(21, k, relaxed=True, allowed={1, 2})}
total, packs = Counter(), 0
for s in range(seeds):
    rnd = random.Random(s); u, v = rnd.sample(range(1, 21), 2); w = rnd.randrange(6, 21)
    F, x, y, m, t, edges, _ = plain
    code, mod = solve(F, [(x[(u, v), 3],), (m[w, 0],)], "p", f"--seed={s}", "--sat", "-t", "20")
    if code != 10: continue
    packs += 1
    col = colouring(edges, x, mod); n, anti = flags(col)
    for name, allowed in (("01", {0, 1}), ("1", {1}), ("12", {1, 2})):
        G, x, y, m, t, edges, _ = enc[name]; A = G.n4
        val = {}
        for e in edges:
            val[y[e]] = e not in col
            for b in range(k): val[x[e, b]] = col.get(e) == b
        for (v, b), l in m.items(): val[l] = any(col.get((v, w)) == b for w in V)
        for T, l in t.items(): val[l] = len({col.get(e, e) for e in itertools.combinations(T, 2)}) == 1
        for (v, z, b), l in A["a"].items(): val[l] = anti.get((v, b)) == z
        for (v, z, q), l in A["S"].items(): val[l] = (v, z) in col and col[v, z] == col.get((v, q))
        for (v, z, q, b), l in A["h"].items():
            val[l] = anti.get((v, b)) == z and col.get((z, q)) == b and (v, z) in col and col[v, z] == col.get((v, q))
        bad = Counter()
        owner = {l: (v, z, b) for (v, z, q, b), l in A["h"].items()}
        for c in G.clauses:
            if all(abs(l) in val for l in c) and not any(val[abs(l)] == (l > 0) for l in c):
                who = {owner[abs(l)] for l in c if abs(l) in owner}
                assert len(who) == 1, ("violated clause outside N4", c)
                bad[who.pop()] += 1
        assert bad == Counter({f: 1 for f, c in n.items() if c not in allowed}), (s, name)
        for c in n.values(): total[name, "allowed" if c in allowed else "forbidden"] += 1
print(f"(A) {packs} packings: violated clauses match the forbidden flags exactly; flags seen: {dict(total)}")
for name, allowed in (("01", {0, 1}), ("1", {1})):
    G, x, *_ , edges, _ = enc[name]
    code, mod = solve(G, [], "q" + name, "--sat", "-t", "60")
    if code == 10:
        n, _a = flags(colouring(edges, x, mod)); assert set(n.values()) <= allowed
        print(f"(B) allowed={sorted(allowed)}: packing found by solver, profile {dict(Counter(n.values()))}")
    else: print(f"(B) allowed={sorted(allowed)}: no result (exit {code})")
