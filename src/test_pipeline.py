#!/usr/bin/env python3
"""End-to-end test of reduction + split + the CNF files that the run really uses.

Question: could a bug make these formulas reject a genuine structure (false UNSAT)?

1. Build random packings of K_21 by edge-disjoint icosahedra with a plain randomized
   search. No SAT solver and no code of encode.py is involved, so the sample cannot
   be biased towards what the encoder happens to accept. Scramble the labels.
2. For every vertex v that lies in 4 blocks and every block b at v, carry out the
   reduction: move (v,b) to (0,B0), the antipode to 6, B0 to its orbit representative
   (cube), the apexes of B1 to their orbit representative (subcase).
3. Take base_XX.cnf of that cube from disk plus the unit clauses of that subcase, and
   fix x, y, m, t, a, S, h to the values read off the graph. Delete only clauses that
   demand something a partial packing visibly lacks:
     - an uncovered edge must be in a block, and in two triangles      (C1, C4)
     - an empty block must have 12 vertices                            (C5)
     - a vertex must be in 4 blocks                                    (C6)
     - n(v,b) is allowed, for flags where it is not                    (N4)
   Each deleted clause is checked to be violated. The rest must be SATISFIABLE.
4. Controls that must be UNSATISFIABLE: one edge removed from a block; the unit
   clauses of a different subcase.

usage: test_pipeline.py tmpdir first_seed number_of_packings
Seeds from 1000 on build the packing around the representative B0 of cube (seed mod 23),
so that all 23 files are tested; the reduction must then find that cube again.
"""
import itertools, json, os, random, subprocess, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from encode import encode
from step1_orbits import build_G
ROOT = HERE + "/../"
V, K = range(21), 7
E = lambda a, b: (a, b) if a < b else (b, a)

# ---------------------------------------------------------------- random packings
def block_from_ring(adj, pole, ring, rnd):
    """Random icosahedron with the given pole and upper ring, inside the graph adj."""
    def rec(q):
        j = len(q)
        if j == 5:
            zs = set.intersection(*[adj[u] for u in q]) - set(ring) - set(q) - {pole}
            return (q, rnd.choice(sorted(zs))) if zs else None
        c = (adj[ring[j]] & adj[ring[(j + 1) % 5]]) - set(ring) - set(q) - {pole}
        if j: c &= adj[q[-1]]
        if j == 4: c &= adj[q[0]]
        c = sorted(c); rnd.shuffle(c)
        for u in c:
            r = rec(q + [u])
            if r: return r
        return None
    r = rec([])
    if r is None: return None
    q, z = r; es = set()
    for j in range(5):
        k = (j + 1) % 5
        es |= {E(pole, ring[j]), E(ring[j], ring[k]), E(ring[j], q[j]), E(ring[k], q[j]), E(q[j], q[k]), E(z, q[j])}
    assert len(es) == 30
    return es

def random_packing(rnd, first=None):
    """4 blocks around one vertex, then as many further blocks as a short search finds.
    If first is given (a B0 block in normal position), it is used as the first block.
    Returns the scrambled blocks and the flag that came from (0, first block)."""
    while True:
        adj = {v: set(V) - {v} for v in V}
        def cut(es):
            for a, b in es: adj[a].discard(b); adj[b].discard(a)
        p = list(range(1, 21)); rnd.shuffle(p)
        rings = [p[5 * i:5 * i + 5] for i in range(4)] if first is None else [[5 * i + j for j in range(1, 6)] for i in range(4)]
        own = [{E(0, u) for u in r} | {E(r[i], r[(i + 1) % 5]) for i in range(5)} for r in rings]
        for o in own: cut(o)
        blocks = []
        for r, o in zip(rings, own):
            es = block_from_ring(adj, 0, r, rnd) if blocks or first is None else first
            if es is None: break
            assert o <= es
            cut(es); blocks.append(es)
        if len(blocks) == 4: break
    for _ in range(400):
        pole = rnd.choice([v for v in V if len(adj[v]) >= 5]); ring = [rnd.choice(sorted(adj[pole]))]
        while len(ring) < 5:
            c = sorted((adj[pole] & adj[ring[-1]]) - set(ring))
            if not c: break
            ring.append(rnd.choice(c))
        if len(ring) == 5 and ring[0] in adj[ring[4]]:
            es = block_from_ring(adj, pole, ring, rnd)
            if es: cut(es); blocks.append(es)
            if len(blocks) == 7: break
    s = list(V); rnd.shuffle(s)
    blocks = [{E(s[a], s[b]) for a, b in es} for es in blocks]
    order = list(range(len(blocks))); rnd.shuffle(order)
    return [blocks[i] for i in order], (s[0], order.index(0))

# ---------------------------------------------------------------- the reduction
H = [g for g in build_G() if g[6] == 6]
REPS = json.load(open(ROOT + "step1/orbits.json"))["reps"]
REPSET = {frozenset(map(tuple, r["edges"])): r["index"] for r in REPS}
SPLIT = json.load(open(ROOT + "step3/split3/split.json"))["cubes"]
P = [[5 * i + j for j in range(1, 6)] for i in range(4)]

def nbrs(es, v): return {a + b - v for a, b in es if v in (a, b)}
def antipode(es, v):
    N = nbrs(es, v); vs = {u for e in es for u in e}
    z, = [w for w in vs - N - {v} if not nbrs(es, w) & N]
    return z
def link_cycle(es, v, start):
    N = nbrs(es, v); c = [start, min(nbrs(es, start) & N)]
    while len(c) < 5: c.append(next(iter((nbrs(es, c[-1]) & N) - {c[-2]})))
    assert c[0] in nbrs(es, c[-1])
    return c
def relabel(blocks, g): return [{E(g[a], g[b]) for a, b in es} for es in blocks]
def name_blocks(blocks):
    """Blocks at 0 are named by their link; the others are sorted as N3 demands."""
    at0 = {}
    for es in blocks:
        N = nbrs(es, 0)
        if N: at0[[set(p) for p in P].index(N)] = es
    rest = [es for es in blocks if not nbrs(es, 0)]
    rest.sort(key=lambda es: [v in {u for e in es for u in e} for v in range(1, 21)], reverse=True)
    return [at0[i] for i in range(4)] + rest

def reduce(blocks, v, b):
    z = antipode(blocks[b], v)
    at = [es for es in blocks if nbrs(es, v)]; assert len(at) == 4
    b1, = [es for es in at if E(v, z) in es]
    others = [es for es in at if es is not blocks[b] and es is not b1]
    g = {v: 0}
    for i, (es, st) in enumerate([(blocks[b], min(nbrs(blocks[b], v))), (b1, z)] + [(es, min(nbrs(es, v))) for es in others]):
        for w, u in zip(link_cycle(es, v, st), P[i]): g[w] = u
    assert sorted(g.values()) == list(V) and g[z] == 6
    B = name_blocks(relabel(blocks, g))
    hits = [(h, REPSET[f]) for h in H if (f := frozenset(E(h[a], h[c]) for a, c in B[0])) in REPSET]
    cubes = {c for _, c in hits}; assert len(cubes) == 1          # exactly one orbit
    cube, = cubes; B = name_blocks(relabel(B, hits[0][0]))
    rep = frozenset(map(tuple, REPS[cube]["edges"])); assert B[0] == rep
    subs = {tuple(s["apex"]): i for i, s in enumerate(SPLIT[cube]["subcases"])}
    found = set()
    for h in H:
        if frozenset(E(h[a], h[c]) for a, c in rep) != rep: continue
        C = name_blocks(relabel(B, h))
        ap = tuple(next(iter((nbrs(C[1], p) & nbrs(C[1], q)) - {0})) for p, q in ((7, 8), (8, 9), (9, 10)))
        if ap in subs: found.add(subs[ap]); keep = C
    assert len(found) == 1                                        # exactly one subcase
    case, = found
    return keep if len(SPLIT[cube]["subcases"]) else None, cube, case

# ---------------------------------------------------------------- the formula on disk
def solve(lines, nv, units, path):
    with open(path, "w") as f:
        f.write(f"p cnf {nv} {len(lines) + len(units)}\n" + "\n".join(lines) + "\n" + "".join(f"{u} 0\n" for u in units))
    r = subprocess.run(["nice", "-n", "19", ROOT + "tools/cadical/build/cadical", "-q", "-n", "-t", "60", path], stdout=subprocess.DEVNULL)
    return {10: "SAT", 20: "UNSAT"}.get(r.returncode, "UNKNOWN")

def check(B, cube, case, path, controls, rnd):
    info = SPLIT[cube]; allowed = set(info["allowed"]); restricted = allowed != {0, 1, 2}
    F, x, y, m, t, edges, _ = encode(21, cube=REPS[cube]["edges"], sym=True, allowed=allowed if restricted else None)
    head, body = open(f"{ROOT}step3/split3/base_{cube:02d}.cnf").read().split("\n", 1)
    lines = body.split("\n")[:-1]; nv = int(head.split()[2])
    assert nv == F.n and len(lines) == len(F.clauses) == int(head.split()[3])
    col = {}
    for i, es in enumerate(B):
        for a, b in es: assert (a, b) not in col; col[a, b] = col[b, a] = i
    anti = {(v, i): antipode(es, v) for i, es in enumerate(B) for v in {u for e in es for u in e}}
    size = Counter(v for v, _ in anti)
    val = {}
    for e in edges:
        val[y[e]] = False                         # the real formula has no uncovered edges
        for b in range(K): val[x[e, b]] = col.get(e) == b
    for (v, b), l in m.items(): val[l] = (v, b) in anti
    for T, l in t.items(): val[l] = len({col.get(e, e) for e in itertools.combinations(T, 2)}) == 1
    nflag = {(v, b): [q for q in V if q not in (v, z) and col.get((z, q)) == b and (v, z) in col and col.get((v, q)) == col[v, z]]
             for (v, b), z in anti.items()}
    assert len(nflag[0, 0]) == info["n"]          # the class of the cube is n(0,B0)
    drop = []
    for u, v in edges:
        if (u, v) not in col:
            drop.append([x[(u, v), b] for b in range(K)] + [y[u, v]])
            ts = [t[u, v, w] for w in V if w not in (u, v)]
            drop += [[y[u, v]] + ts[:i] + ts[i + 1:] for i in range(19)]
    for v in V:
        for S4 in itertools.combinations(range(K), 4):
            if not any((v, b) in anti for b in S4): drop.append([m[v, b] for b in S4])
    if restricted:
        A = F.n4
        for (v, z, b), l in A["a"].items(): val[l] = anti.get((v, b)) == z
        for (v, z, q), l in A["S"].items(): val[l] = (v, z) in col and col[v, z] == col.get((v, q))
        for (v, z, q, b), l in A["h"].items(): val[l] = anti.get((v, b)) == z and q in nflag[v, b]
        for (v, b), qs in nflag.items():
            z = anti[v, b]
            if len(qs) == 2 and 2 not in allowed: drop.append([-A["h"][v, z, q, b] for q in qs])
            if not qs and 0 not in allowed: drop.append([-A["a"][v, z, b], y[v, z]] + [A["h"][v, z, q, b] for q in V if q not in (v, z)])
    for c in drop: assert not any(val[abs(l)] == (l > 0) for l in c)      # really violated
    xs = {x[e, b] for e in edges for b in range(K)}
    c5 = [c[0] for c in F.clauses if len(c) == 1 and c[0] > 0 and c[0] not in xs]; assert len(c5) == K
    dropped = {" ".join(map(str, c)) + " 0" for c in drop} | {f"{c5[b]} 0" for b in range(len(B), K)}
    kept = [l for l in lines if l not in dropped]
    assert len(lines) - len(kept) == len(dropped) == len(drop) + K - len(B)
    subs = info["subcases"]; units = subs[case]["units"]
    full = units + [v if w else -v for v, w in val.items()]
    res = [solve(kept, nv, full, path)]
    if controls:
        xu = [v if val[v] else -v for v in sorted(xs)]
        res.append(solve(kept, nv, units + xu, path))                     # x alone: SAT
        e = rnd.choice(sorted(B[2])); l = x[e, 2]                         # remove one edge of B2
        cov = {" ".join(map(str, c)) + " 0" for c in [[x[e, b] for b in range(K)] + [y[e]]]}
        res.append(solve([c for c in kept if c not in cov], nv, [-u if u == l else u for u in xu], path))
        other = rnd.choice([s for i, s in enumerate(subs) if i != case])["units"]
        res.append(solve(kept, nv, other + xu, path))                     # wrong subcase
    os.remove(path)
    return res

def main():
    tmp, first, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    tally, cubes, nb, bad = Counter(), Counter(), Counter(), 0
    for seed in range(first, first + count):
        rnd = random.Random(seed); target = seed % 23 if seed >= 1000 else None
        pk, flag0 = random_packing(rnd, target if target is None else {tuple(e) for e in REPS[target]["edges"]}); nb[len(pk)] += 1
        flags = [(v, b) for v in V if sum(bool(nbrs(es, v)) for es in pk) == 4 for b in range(len(pk)) if nbrs(pk[b], v)]
        rnd.shuffle(flags)
        if target is not None: flags = [flag0] + [f for f in flags if f != flag0][:1]
        for j, (v, b) in enumerate(flags[:4]):
            B, cube, case = reduce(pk, v, b)
            assert j or target in (None, cube)
            r = check(B, cube, case, f"{tmp}/pipe_{seed}.cnf", j == 0, rnd)
            want = ["SAT", "SAT", "UNSAT", "UNSAT"][:len(r)]
            bad += r != want; cubes[cube] += 1
            for name, a in zip(("genuine packing accepted", "same, only x fixed", "edge removed: rejected", "wrong subcase: rejected"), zip(r, want)):
                tally[name, "ok" if a[0] == a[1] else "WRONG " + a[0]] += 1
            if r != want: print("MISMATCH seed", seed, "flag", (v, b), "cube", cube, "case", case, r, flush=True)
    print(json.dumps(dict(seeds=[first, first + count - 1], packings_by_blocks=nb, cubes_hit=dict(sorted(cubes.items())),
                          results={f"{a}: {b}": c for (a, b), c in tally.items()}, mismatches=bad)), flush=True)

if __name__ == "__main__": main()
